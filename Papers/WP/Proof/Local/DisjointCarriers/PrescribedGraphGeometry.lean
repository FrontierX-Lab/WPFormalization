import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.AmalgamPingPong
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCuffHalfplanes

/-! Every oriented seam in the actual graph has a precisely invariant
halfplane in its original piece. In the common graph coordinates these are
the geometric inputs of the reduced-word argument. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreCover
open WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

private abbrev PosSlot (v : Fin D.components) :=
  {i : Fin (D.boundaryCount v) // 0 < D.boundaryLengths x.val v i}

private def slot (s : Fin r × Fin 2) : PosSlot (x := x) (D.edgeVertex s) :=
  ⟨prescribedCuffSlot D s.1 s.2,by rw [prescribedCuffSlot_length]; exact x.property _⟩

private theorem slot_sigma_injective :
    Function.Injective (fun s : Fin r × Fin 2 => (⟨D.edgeVertex s,slot (x := x) s⟩ : Σ v, PosSlot (x := x) v)) :=
  (prescribed_positive_cuff_equiv D x).injective

local notation "V[" e "]" => D.edgeVertex e
local notation "Fr[" e "]" => F.frame e.1 e.2
local notation "Surf[" a "]" => BorderedWP.markedImage (ρ a)
local notation "Core[" a "]" => coreDomain Surf[a].val.group
local notation "Slot[" e "]" => slot (D := D) (x := x) e
local notation "act[" g "]" => (fun z : ℍ => (g : PSL2) • z)

def placedInterior (q : Fin D.components → PSL2) (c : Fin D.components) : Set ℍ :=
  act[q c] '' interior (Core[c])

def rawExterior (e : Fin r × Fin 2) : Set ℍ := {z | ((Fr[e])⁻¹ • z).re < 0}

def placedExterior (e : Fin r × Fin 2) : Set ℍ :=
  act[q V[e]] '' F.rawExterior e

private theorem closure_exterior (e : Fin r × Fin 2) :
    closure (F.placedExterior q e) = act[q V[e]] '' closure (F.rawExterior e) :=
  ((Homeomorph.smul (q (V[e]))).image_closure _).symm

private theorem rawExterior_closure_subset (e : Fin r × Fin 2) :
    closure (F.rawExterior e) ⊆ {z | ((Fr[e])⁻¹ • z).re ≤ 0} :=
  closure_minimal (fun z hz => (show ((Fr[e])⁻¹ • z).re < 0 from hz).le)
    (isClosed_le (by fun_prop) continuous_const)

private theorem rawExterior_positive_of_not_mem_closure (e : Fin r × Fin 2) {z : ℍ}
    (hz : z ∉ closure (F.rawExterior e)) : 0 < ((Fr[e])⁻¹ • z).re := by
  apply lt_of_not_ge
  intro hn
  rcases lt_or_eq_of_le hn with hneg | hZero
  · exact hz (subset_closure hneg)
  · exact hz (axis_subset_closure_negative (Fr[e]) ((frame_axis_iff (Fr[e]) z).mpr hZero))

private theorem strict_core_inward (e : Fin r × Fin 2) {z : ℍ} (hz : z ∈ interior (Core[V[e]])) :
    0 < ((Fr[e])⁻¹ • z).re := by
  apply lt_of_le_of_ne (F.inward e.1 e.2 z (interior_subset hz))
  intro h
  have hAxis : z ∈ axisSet (prescribedCuffDeck W₀ D st x ρ e.1 e.2) :=
    (F.axis_exact e.1 e.2).symm ▸ (frame_axis_iff _ z).mpr h.symm
  exact ((ρ (V[e])).property.boundary_frontier _ (Slot[e]).property hAxis).2 hz

private theorem interior_preserved (c : Fin D.components)
    (g : placedGroup (ρ := ρ) q c) (z : ℍ) (hz : z ∈ placedInterior (ρ := ρ) q c) :
    (g : PSL2) • z ∈ placedInterior (ρ := ρ) q c := by
  obtain ⟨a,ha,hg⟩ := g.property
  obtain ⟨y,hy,rfl⟩ := hz
  have hMap := Subgroup.mem_normalizer_iff_map_conj_eq.mp ((Surf[c]).val.group.le_normalizer ha)
  have hCore : (Homeomorph.smul (a : PSL2)) '' Core[c] = Core[c] := (conjugate_coreDomain (Surf[c]) (Surf[c]) a hMap).symm
  have hInt : (a : PSL2) • y ∈ interior (Core[c]) := by
    change (Homeomorph.smul (a : PSL2)) y ∈ interior (Core[c])
    rw [← hCore, ← (Homeomorph.smul (a : PSL2)).image_interior]
    exact mem_image_of_mem _ hy
  refine ⟨a • y,hInt,?_⟩
  rw [← hg]
  change q c • (a • y) = (q c * a * (q c)⁻¹) • (q c • y)
  simp only [mul_smul,inv_smul_smul]

private theorem interior_disjoint_exterior_closure (e : Fin r × Fin 2) :
    Disjoint (placedInterior (ρ := ρ) q (V[e])) (closure (F.placedExterior q e)) := by
  rw [F.closure_exterior q e]
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ hClose
  have hCl := (Homeomorph.smul (q (V[e]))).injective.mem_set_image.mp hClose
  have hl : ((Fr[e])⁻¹ • y).re ≤ 0 := F.rawExterior_closure_subset e hCl
  exact (not_lt_of_ge hl) (F.strict_core_inward e hy)

private theorem crossing_from_other_halfplane (e : Fin r × Fin 2) (z : ℍ)
    (hz : z ∉ closure (F.placedExterior q (e.1,e.2.rev))) :
    F.directed q e • z ∈ F.placedExterior q e := by
  let t := (e.1,e.2.rev)
  let y := (q (V[t]))⁻¹ • z
  have hZ : q (V[t]) • y = z := smul_inv_smul _ _
  have hY : y ∉ closure (F.rawExterior t) := by
    intro h
    apply hz
    rw [F.closure_exterior]
    exact ⟨y,h,hZ⟩
  have hPos := F.rawExterior_positive_of_not_mem_closure t hY
  obtain ⟨e,j⟩ := e
  fin_cases j
  · refine ⟨(F.motion e)⁻¹ • y, ?_,?_⟩
    · apply (F.negative_crossing e _).mpr
      rw [smul_inv_smul]
      exact hPos
    · rw [← hZ]
      change q (V[(e,0)]) • ((F.motion e)⁻¹ • y) = (F.forward q e)⁻¹ • (q (V[(e,1)]) • y)
      simp only [forward,mul_inv_rev,mul_smul,inv_inv,inv_smul_smul]
  · refine ⟨F.motion e • y,(F.positive_crossing e y).mp hPos,?_⟩
    rw [← hZ]
    change q (V[(e,1)]) • (F.motion e • y) = F.forward q e • (q (V[(e,0)]) • y)
    simp only [forward,mul_smul,inv_smul_smul]

private theorem signedPowers (a : PSL2) (j : ℤ) (hj : j = 1 ∨ j = -1) :
    Subgroup.zpowers (a ^ j) = Subgroup.zpowers a := by
  rcases hj with rfl | rfl <;> simp [Subgroup.zpowers_inv]

/-- Distinct actual cuff lifts have disjoint closed outside halfplanes. -/
theorem placedExterior_closed_precise (e f : Fin r × Fin 2) (h : V[e] = V[f])
    (g : placedGroup (ρ := ρ) q (V[e]))
    (hBad : e ≠ f ∨ (g : PSL2) ∉ Subgroup.zpowers (F.placedDeck q e)) :
    Disjoint (act[g.val] '' closure (F.placedExterior q e)) (closure (F.placedExterior q f)) := by
  have hExist (c : Fin D.components) := actual_labelled_boundary_halfplanes_precisely_invariant (ρ c)
  choose E _hDetails hFrames hPrecision using hExist
  let toSigma (s : Fin r × Fin 2) : Σ c, PosSlot (x := x) c := ⟨V[s],Slot[s]⟩
  let moved (p : Σ c, PosSlot (x := x) c) := act[q p.1] '' E p.1 p.2
  have hMoves (s : Fin r × Fin 2) : F.placedExterior q s = moved (toSigma s) := by
    dsimp only [placedExterior, rawExterior, moved, toSigma]
    rw [← hFrames (V[s]) (Slot[s]) (Fr[s]) (F.axis_exact s.1 s.2).symm (F.inward s.1 s.2)]
  let i := Slot[e]
  let j : PosSlot (x := x) (V[e]) := cast (congrArg (PosSlot (x := x)) h.symm) (Slot[f])
  have hSigma : (⟨V[e],j⟩ : Σ c, PosSlot (x := x) c) = toSigma f := by
    apply Sigma.ext h
    dsimp only [j,toSigma]
    exact cast_heq _ _
  have hMv : moved (⟨V[e],j⟩ : Σ c, PosSlot (x := x) c) = F.placedExterior q f := by
    rw [hSigma,← hMoves f]
  obtain ⟨a,ha,hG⟩ := g.property
  let δ : Deck (Surf[V[e]]) := ⟨a,ha⟩
  have hCuff : ¬ (i = j ∧ δ ∈ Subgroup.zpowers (labelledBoundaryDeck (ρ (V[e])) i.val)) := by
    rintro ⟨hij,hPow⟩
    have hEF : e = f := slot_sigma_injective (x := x) (by
      change (⟨V[e],i⟩ : Σ c, PosSlot (x := x) c) = toSigma f
      rw [hij,hSigma])
    have hPow' : a ∈ Subgroup.zpowers (labelledBoundaryDeck (ρ (V[e])) i.val : PSL2) := by
      obtain ⟨k,hk⟩ := hPow
      exact ⟨k,congrArg (fun u : Deck (Surf[V[e]]) => (u : PSL2)) hk⟩
    have hImage : (g : PSL2) ∈ Subgroup.zpowers (F.placedDeck q e) := by
      let m : PSL2 →* PSL2 := (MulAut.conj (q (V[e]))).toMonoidHom
      change (g : PSL2) ∈ Subgroup.zpowers (m
        ((prescribedCuffDeck W₀ D st x ρ e.1 e.2) ^ F.sign e.1 e.2))
      rw [← m.map_zpowers, signedPowers _ _ (F.sign_valid e.1 e.2)]
      exact ⟨a,hPow',hG⟩
    exact hBad.elim (fun hh => hh hEF) (fun hh => hh hImage)
  have hDisjoint := (hPrecision (V[e]) i j δ).2 hCuff
  rw [hMoves e,← hMv]
  have hClosed : closure (moved ⟨V[e],j⟩) = act[q V[e]] '' closure (E (V[e]) j) :=
    ((Homeomorph.smul (q (V[e]))).image_closure _).symm
  have hClosedE : closure (moved (toSigma e)) = act[q V[e]] '' closure (E (V[e]) i) :=
    ((Homeomorph.smul (q (V[e]))).image_closure _).symm
  rw [hClosed,hClosedE]
  have hSmul : act[g.val] '' (act[q V[e]] '' closure (E (V[e]) i)) =
      act[q V[e]] '' (act[a] '' closure (E (V[e]) i)) := by
    rw [image_image,image_image]
    congr 1
    funext y
    rw [← hG]
    change (q (V[e]) * a * (q (V[e]))⁻¹) • (q (V[e]) • y) = q (V[e]) • (a • y)
    simp only [mul_smul,inv_smul_smul]
  rw [hSmul]
  exact hDisjoint.image
    (Homeomorph.smul (q (V[e]))).injective.injOn (subset_univ _) (subset_univ _)

/-- All halfplanes in the same prescribed marked graph satisfy the exact
geometric reduced-word hypotheses in the common coordinate. -/
def nativeGeometry : GraphSeam.Geometry (F.nativeAlgebra q) ℍ where
  interior := placedInterior (ρ := ρ) q
  exterior := F.placedExterior q
  preserves := interior_preserved (ρ := ρ) q
  disjoint_closed := F.interior_disjoint_exterior_closure q
  crossing := F.crossing_from_other_halfplane q
  precise e f h g hg := (F.placedExterior_closed_precise q e f h g hg).mono_left (image_mono subset_closure)

/-- Discreteness on the very same placement and identity-route family. -/
theorem native_generated_discrete (root : Fin D.components) (hRoot : q root = 1)
    (hPaths : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) :
    DiscreteTopology (GraphSeam.generated (F.nativeAlgebra q)) := by
  let A := F.nativeAlgebra q
  let P := F.nativeGeometry q
  have hLe : A.group root ≤ GraphSeam.generated A :=
    fun g hg => Subgroup.subset_closure (Or.inl ⟨root,hg⟩)
  have hSup : GraphSeam.generated A ⊔ A.group root = GraphSeam.generated A := sup_eq_left.mpr hLe
  let C := P.interior root
  have hOpen : IsOpen C := (Homeomorph.smul (q root)).isOpenMap _ isOpen_interior
  have hNonempty : C.Nonempty := (ρ root).property.core_interior_nonempty.image _
  let _ : DiscreteTopology (A.group root) := by
    have hQ : A.group root = (ρ root).val.hom.range := by
      change PrescribedGraphFrames.placedGroup (ρ := ρ) q root = _
      unfold PrescribedGraphFrames.placedGroup
      rw [hRoot]
      have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
        ext g
        simp
      rw [hId,Subgroup.map_id]
    exact hQ.symm ▸ (ρ root).property.discrete
  change DiscreteTopology (GraphSeam.generated A)
  rw [← hSup]
  exact discreteTopology_sup_of_interior_return (GraphSeam.generated A) (A.group root) C hOpen hNonempty
    (fun g hg z hz hg' => (GraphSeam.ambient_interior_return P hPaths (hSup ▸ hg) hz hg').2)

end PrescribedGraphFrames

/-- The full original prescribed graph generates one discrete PSL₂ group.
Every physical interior identification remains inside a single prescribed
piece and its placed deck group. The original nonseparating stable letters
are included in this group, as well as the separating edge transitions. -/
theorem actual_prescribed_graph_discrete_and_interior_returns
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) :
    let F := actual_prescribed_graph_frames W₀ D st x ρ τ
    ∃ q : Fin D.components → PSL2, q root = 1 ∧
      let A := F.nativeAlgebra q
      let P := F.nativeGeometry q
      DiscreteTopology (GraphSeam.generated A) ∧
      ∀ (a b : Fin D.components) (g : PSL2), g ∈ GraphSeam.generated A →
        ∀ z ∈ P.interior b, g • z ∈ P.interior a → a = b ∧ g ∈ A.group a := by
  intro F
  obtain ⟨q,hRoot,hPaths⟩ := F.exists_placed_graph_identity_routes hConn root
  let A := F.nativeAlgebra q
  let P := F.nativeGeometry q
  have hRet (a b : Fin D.components) (g : PSL2) (hg : g ∈ GraphSeam.generated A)
      (z : ℍ) (hz : z ∈ P.interior b) (hgz : g • z ∈ P.interior a) : a = b ∧ g ∈ A.group a :=
    GraphSeam.ambient_interior_return P hPaths hg hz hgz
  exact ⟨q,hRoot,F.native_generated_discrete q root hRoot hPaths,hRet⟩

end WP.V5.Stage1.DisjointCarriers
