import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphParent

/-! A named parent waist is read on one chosen side of each actual seam.
Exact closed-core returns preserve that name and its primitive cyclic
stabilizer, including when the gluing graph has self-loops. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

local notation "V[" e "]" => D.edgeVertex e
local notation "C[" i "]" => coreDomain (ρ i).val.hom.range
local notation "S[" e "]" => (e.1,e.2.rev)
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)
local notation "J" => F.nativeAlgebra q

def placedAxis (e : Fin r × Fin 2) : Set ℍ :=
  (Homeomorph.smul (q (V[e]))) '' range (conjugateAxis (F.frame e.1 e.2))

def placedClosedCore (v : Fin D.components) : Set ℍ :=
  (Homeomorph.smul (q v)) '' C[v]

theorem axis_in_marked_frontier (e : Fin r × Fin 2) :
    range (conjugateAxis (F.frame e.1 e.2)) ⊆ frontier C[V[e]] := by
  rw [← F.axis_exact e.1 e.2]
  exact (ρ (V[e])).property.boundary_frontier _
    ((prescribedCuffSlot_length D x e.1 e.2).symm ▸ x.property _)

theorem placedAxis_subset_closedCore (e : Fin r × Fin 2) :
    F.placedAxis q e ⊆ placedClosedCore (ρ := ρ) q (V[e]) :=
  image_mono ((F.axis_in_marked_frontier e).trans (coreDomain_closed _).frontier_subset)

private theorem placedAxis_subset_exterior_closure (e : Fin r × Fin 2) :
    F.placedAxis q e ⊆ closure (F.placedExterior q e) := by
  change (Homeomorph.smul (q (V[e]))) '' _ ⊆
    closure ((Homeomorph.smul (q (V[e]))) '' F.rawExterior e)
  rw [← (Homeomorph.smul (q (V[e]))).image_closure]
  exact image_mono (axis_subset_closure_negative (F.frame e.1 e.2))

/-- A vertex deck map can match named cuff axes at a point only in the
same cuff and by its exact primitive cyclic stabilizer. -/
theorem placedAxis_hit_by_vertex {e f : Fin r × Fin 2} (h : V[e] = V[f])
    (g : (J).group (V[e])) {z : ℍ} (hz : z ∈ F.placedAxis q e)
    (hgz : (g : PSL2) • z ∈ F.placedAxis q f) :
    e = f ∧ (g : PSL2) ∈ Subgroup.zpowers (F.placedDeck q e) := by
  by_contra hBad
  have hSep := F.placedExterior_closed_precise q e f h g (not_and_or.mp hBad)
  exact Set.disjoint_left.mp hSep ⟨z,F.placedAxis_subset_exterior_closure q e hz,rfl⟩
    (F.placedAxis_subset_exterior_closure q f hgz)

private theorem forward_cuff_axis_of_closed_crossing (e : Fin r) (z : ℍ)
    (hz : z ∈ C[V[(e,0)]]) (hg : F.motion e • z ∈ C[V[(e,1)]]):
    z ∈ range (conjugateAxis (F.frame e 0)) ∧
      F.motion e • z ∈ range (conjugateAxis (F.frame e 1)) := by
  have hx₀ := F.inward e 0 z hz
  have h₁ := F.inward e 1 (F.motion e • z) hg
  have hx₁ : ((F.frame e 0)⁻¹ • z).re ≤ 0 :=
    le_of_not_gt fun h => (not_lt_of_ge h₁) ((F.positive_crossing e z).mp h)
  have hFrame := (frame_axis_iff (F.frame e 0) z).mpr (le_antisymm hx₁ hx₀)
  refine ⟨hFrame,?_⟩
  obtain ⟨t,rfl⟩ := hFrame
  exact ⟨τ e-t,(F.twist e t).symm⟩

/-- A single specified directed move between closed pieces can land on
the other piece only at the original two matching cuffs. -/
theorem one_crossing_on_the_original_cuffs (e : Fin r × Fin 2) (z : ℍ)
    (hz : z ∈ placedClosedCore (ρ := ρ) q (V[S[e]]))
    (hgz : F.directed q e • z ∈ placedClosedCore (ρ := ρ) q (V[e])) :
    z ∈ F.placedAxis q (S[e]) ∧ F.directed q e • z ∈ F.placedAxis q e := by
  obtain ⟨e,j⟩ := e
  fin_cases j
  · obtain ⟨y,hy,rfl⟩ := hz
    change (F.forward q e)⁻¹ • (q (V[(e,1)]) • y) ∈ placedClosedCore (ρ := ρ) q (V[(e,0)]) at hgz
    have hQ : (F.forward q e)⁻¹ • (q (V[(e,1)]) • y) =
        q (V[(e,0)]) • ((F.motion e)⁻¹ • y) := by
      simp only [forward,mul_inv_rev,mul_smul,inv_inv,inv_smul_smul]
    rw [hQ] at hgz
    have hY : (F.motion e)⁻¹ • y ∈ C[V[(e,0)]] :=
      (Homeomorph.smul (q (V[(e,0)]))).injective.mem_set_image.mp hgz
    have hForward : F.motion e • ((F.motion e)⁻¹ • y) = y := smul_inv_smul _ _
    have hAxis := F.forward_cuff_axis_of_closed_crossing e _ hY (hForward.symm ▸ hy)
    change q (V[(e,1)]) • y ∈ F.placedAxis q (e,1) ∧
      (F.forward q e)⁻¹ • (q (V[(e,1)]) • y) ∈ F.placedAxis q (e,0)
    rw [hQ]
    exact ⟨⟨y,hForward ▸ hAxis.2,rfl⟩,⟨_,hAxis.1,rfl⟩⟩
  · obtain ⟨y,hy,rfl⟩ := hz
    change F.forward q e • (q (V[(e,0)]) • y) ∈ placedClosedCore (ρ := ρ) q (V[(e,1)]) at hgz
    have hQ : F.forward q e • (q (V[(e,0)]) • y) = q (V[(e,1)]) • (F.motion e • y) := by
      simp only [forward,mul_smul,inv_smul_smul]
    rw [hQ] at hgz
    have hY : F.motion e • y ∈ C[V[(e,1)]] :=
      (Homeomorph.smul (q (V[(e,1)]))).injective.mem_set_image.mp hgz
    have hAxis := F.forward_cuff_axis_of_closed_crossing e y hy hY
    change q (V[(e,0)]) • y ∈ F.placedAxis q (e,0) ∧
      F.forward q e • (q (V[(e,0)]) • y) ∈ F.placedAxis q (e,1)
    rw [hQ]
    exact ⟨⟨_,hAxis.1,rfl⟩,⟨_,hAxis.2,rfl⟩⟩

private theorem vertex_preserves_closedCore (v : Fin D.components) (g : (J).group v) {z : ℍ}
    (hz : z ∈ placedClosedCore (ρ := ρ) q v) : (g : PSL2) • z ∈ placedClosedCore (ρ := ρ) q v := by
  have hz' : z ∈ closure ((F.nativeGeometry q).interior v) := by
    change z ∈ closure (placedInterior (ρ := ρ) q v)
    rwa [placedInterior_closure]
  have hg := Word.closed_core_preserved (F.nativeGeometry q) v g hz'
  change (g : PSL2) • z ∈ closure (placedInterior (ρ := ρ) q v) at hg
  rwa [placedInterior_closure] at hg

/-- Reading each parent seam on its labelled side one, every ambient
pointwise match has the same seam and the exact original cyclic deck
stabilizer. A single crossing between two side-one representatives is
impossible because it must depart and arrive on opposite half-sides. -/
theorem placed_parent_seam_hit (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    {g : PSL2} (hg : g ∈ H) {e f : Fin r} {z : ℍ}
    (hz : z ∈ F.placedAxis q (e,1)) (hgz : g • z ∈ F.placedAxis q (f,1)) :
    e = f ∧ g ∈ Subgroup.zpowers (F.placedDeck q (e,1)) := by
  obtain ⟨w,hw,hOne⟩ := F.actual_graph_closed_core_return_of_identity_routes q hConnect hg
    (F.placedAxis_subset_closedCore q (e,1) hz) (F.placedAxis_subset_closedCore q (f,1) hgz)
  rcases Word.zero_or_one_crossing w hOne with ⟨hSide,hVert⟩ | ⟨s,hT,hS,k,a,hEval⟩
  · rw [hw] at hVert
    let k : (J).group (V[(e,1)]) := ⟨g,hSide ▸ hVert⟩
    have h := F.placedAxis_hit_by_vertex q hSide.symm k hz hgz
    exact ⟨congrArg Prod.fst h.1,h.2⟩
  · change V[s] = V[(f,1)] at hT
    change V[S[s]] = V[(e,1)] at hS
    have hG : g = (k : PSL2) * F.directed q s * (a : PSL2) := hw.symm.trans hEval
    let ka : (J).group (V[s]) := ⟨k.val,hT.symm ▸ k.property⟩
    let aa : (J).group (V[S[s]]) := ⟨a.val,hS.symm ▸ a.property⟩
    have hz' : (aa : PSL2) • z ∈ placedClosedCore (ρ := ρ) q (V[S[s]]) :=
      F.vertex_preserves_closedCore q _ aa (hS.symm ▸ F.placedAxis_subset_closedCore q (e,1) hz)
    have hLater : F.directed q s • ((aa : PSL2) • z) ∈ placedClosedCore (ρ := ρ) q (V[s]) := by
      have hEnd : g • z ∈ placedClosedCore (ρ := ρ) q (V[s]) :=
        hT.symm ▸ F.placedAxis_subset_closedCore q (f,1) hgz
      have h := F.vertex_preserves_closedCore q _ ka⁻¹ hEnd
      rw [hG,mul_smul,mul_smul] at h
      change (k.val)⁻¹ • (k.val • (F.directed q s • (a.val • z))) ∈ _ at h
      rwa [inv_smul_smul] at h
    have hAxes := F.one_crossing_on_the_original_cuffs q s ((aa : PSL2) • z) hz' hLater
    have heqS : (e,1) = S[s] :=
      (F.placedAxis_hit_by_vertex q hS.symm a hz hAxes.1).1
    have heqT : s = (f,1) := (F.placedAxis_hit_by_vertex q hT ka hAxes.2 (by
      change (k : PSL2) • (F.directed q s • ((a : PSL2) • z)) ∈ F.placedAxis q (f,1)
      rwa [← mul_smul,← mul_smul,← hG])).1
    have hm : (1 : Fin 2) = (1 : Fin 2).rev := by
      have h := congrArg Prod.snd heqS
      rw [heqT] at h
      exact h
    exact ((by decide : (1 : Fin 2) ≠ (1 : Fin 2).rev) hm).elim

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
