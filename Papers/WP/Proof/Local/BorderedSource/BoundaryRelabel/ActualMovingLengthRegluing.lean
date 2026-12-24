import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousPrescribedLengthGraph
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.VariableLengthClosedSeamCrossing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ClosedSeamHomeomorphism
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetwistChamberGerms
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedLiftGerm

/-! Pointwise reglue the varying physical pieces with the same moving
graph word, maintaining the positive orientation of the given piece germs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology.PlaneIsotopy
open WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c} {τ : X → Fin r → ℝ}
  (F : ∀ t, PrescribedGraphFrames W₀ D st (x t) (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2))

local notation "Q[" t "]" => (fun c => q c t)
local notation "A₀" => continuousPrescribedLengthAlgebra F hρ hF σ hσ q
local notation "B[" t "]" => (F t).nativeAlgebra Q[t]
local notation "G[" t "]" => (F t).nativeGeometry Q[t]
local notation "K[" t ";" c "]" => closure ((G[t]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" t ";" e ";" a "]" => (q (V[e]) t • conjugateAxis ((F t).frame e.1 e.2) a)
local notation "U[" t ";" c ";" a "]" => (q c t * (ρ t c).val.hom a * (q c t)⁻¹)

variable (root : Fin D.components)
  (hPaths : ∀ a b, ∃ z : Word (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) a b, z.eval = 1)

local notation "m[" t "]" => continuousPrescribedLengthEquiv F hρ hF σ hσ q root hPaths t

/-- Two developed groups are compared by evaluation of the same
continuous marked words in their actual raw coordinate frames. -/
def prescribedLengthGraphBetween (s t : X) : generated B[s] ≃* generated B[t] :=
  (m[s]).symm.trans (m[t])

private theorem prescribedLengthGraphBetween_vertex (s t : X) (c : Fin D.components)
    (d : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val) :
    let g : (B[s]).group c := ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩
    (prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
      (vertexInGenerated c g) : PSL2) = U[t;c;d] := by
  let f := continuousPrescribedVertex hρ q c d
  let u : generated (A₀) :=
    ⟨f,Subgroup.subset_closure (Or.inl ⟨c,⟨d,rfl⟩⟩)⟩
  have he : (m[s]).symm (vertexInGenerated c ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩) = u := by
    apply (m[s]).injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext rfl
  change ((m[t]) ((m[s]).symm (vertexInGenerated c ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩)) : PSL2) = _
  rw [he]
  rfl

private theorem prescribedLengthGraphBetween_transition (s t : X) (e : Fin r × Fin 2) :
    (prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
      (seamInGenerated (A := B[s]) e) : PSL2) = (B[t]).transition e := by
  let u := seamInGenerated (A := A₀) e
  have he : (m[s]).symm (seamInGenerated (A := B[s]) e) = u := by
    apply (m[s]).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    obtain ⟨i,j⟩ := e
    fin_cases j <;> rfl
  change ((m[t]) ((m[s]).symm (seamInGenerated (A := B[s]) e)) : PSL2) = _
  rw [he]
  obtain ⟨i,j⟩ := e
  fin_cases j <;> rfl

variable (s t : X) (M : Fin D.components → ℍ → ℍ)

/-- An actual map on each closed original piece retains its based vertex
word and the exact arclength transport on both directed incidences. -/
structure MovingLengthPieceMaps : Prop where
  continuous : ∀ c, ContinuousOn (M c) K[s;c]
  mapsTo : ∀ c, MapsTo (M c) K[s;c] K[t;c]
  vertex : ∀ c (d : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val)
      z, z ∈ K[s;c] → M c (U[s;c;d] • z) = U[t;c;d] • M c z
  sideZero : ∀ (e : Fin r) (a : ℝ), M (V[(e,0)]) L[s;(e,0);a] =
    L[t;(e,0);((x t).val e / (x s).val e) * a]
  sideOne : ∀ (e : Fin r) (a : ℝ), M (V[(e,1)]) L[s;(e,1);a] =
    L[t;(e,1);((x t).val e / (x s).val e) * a + τ t e - ((x t).val e / (x s).val e) * τ s e]

include hPaths in
private theorem original_moving_length_closed_germ (u : X) (hRoot : q root = 1) (z : ℍ) :
    ∃ (a b : Fin D.components) (j k : generated B[u]),
      (Homeomorph.smul j.val) '' K[u;a] ∪ (Homeomorph.smul k.val) '' K[u;b] ∈ 𝓝 z := by
  have hr : q root u = 1 := congrArg (fun a : C(X, PSL2) => a u) hRoot
  let hP := continuous_prescribed_length_identity_paths F hρ hF σ hσ q hPaths u
  obtain ⟨Γ,cut,hDeck,_,_,hs,hA,_,_,_,_⟩ := (F u).actual_cofinite_parent_marked_geometry
    Q[u] (original_childCuffAtlas (ρ := ρ u)) root hr hP
  have hAxes := (F u).downstairsCut_eq_projectedSideAxes Q[u] Γ.val cut
    (fun e => (hA e).2.1) (fun e => (hA e).2.2)
  exact (F u).actual_prescribed_two_closed_piece_germs Q[u] Γ.val cut hDeck hP hAxes hs root z

private theorem exists_moving_length_closed_map (hRoot : q root = 1)
    (hM : MovingLengthPieceMaps F q s t M) :
    let G := prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
    ∃ f : ℍ → ℍ,
      (∀ (c : Fin D.components) (j : generated B[s]) (z : ℍ), z ∈ K[s;c] →
        f (j.val • z) = (G j).val • M c z) ∧
      ∀ (j : generated B[s]) (z : ℍ), f (j.val • z) = (G j).val • f z := by
  intro i
  let m := (generated B[t]).subtype.comp i.toMonoidHom
  have hGerm := original_moving_length_closed_germ F hρ hF σ hσ q root hPaths s hRoot
  have hCover (z : ℍ) :
      ∃ (a : Fin D.components) (j : generated B[s]) (p : ℍ), p ∈ K[s;a] ∧ j.val • p = z := by
    obtain ⟨a,b,j,k,hG⟩ := hGerm z
    rcases mem_of_mem_nhds hG with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact ⟨a,j,p,hp,rfl⟩
    · exact ⟨b,k,p,hp,rfl⟩
  refine exists_equivariant_closed_regluing (G[s]) m M ((F s).nativeClosedHalfplaneSeparation Q[s])
    (continuous_prescribed_length_identity_paths F hρ hF σ hσ q hPaths s) ?_ ?_ hCover
  · intro c k z hz
    obtain ⟨_,⟨d,rfl⟩,hd⟩ := Subgroup.mem_map.mp k.property
    have hk : (⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩ : (B[s]).group c) = k := Subtype.ext hd
    rw [← hk]
    change M c (U[s;c;d] • z) =
      (i (vertexInGenerated (A := B[s]) c ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩)).val • M c z
    rw [prescribedLengthGraphBetween_vertex F hρ hF σ hσ q root hPaths s t c d]
    exact hM.vertex c d z hz
  · intro e z hz hw
    change M (V[e]) ((F s).directed Q[s] e • z) =
      (i (seamInGenerated (A := B[s]) e)).val • M (V[(e.1,e.2.rev)]) z
    rw [prescribedLengthGraphBetween_transition F hρ hF σ hσ q root hPaths s t e]
    apply variable_length_directed_closed_crossings (F s) (F t) Q[s] Q[t] M hM.sideZero hM.sideOne
    · rwa [placedClosedCore,← placedInterior_closure (ρ := ρ s) Q[s]]
    · rwa [placedClosedCore,← placedInterior_closure (ρ := ρ s) Q[s]]

/-- Compatible actual moving piece maps give a positive ambient plane
homeomorphism, equivariant for the same exact evaluated deck words. -/
theorem exists_actual_moving_length_regluing (hRoot : q root = 1)
    (N : Fin D.components → ℍ → ℍ)
    (hM : MovingLengthPieceMaps F q s t M) (hN : MovingLengthPieceMaps F q t s N)
    (hNM : ∀ c, EqOn (N c ∘ M c) id K[s;c]) (hMN : ∀ c, EqOn (M c ∘ N c) id K[t;c])
    (P₀ : ℍ ≃ₜ ℍ) (hP₀ : IsotopicToIdentity P₀)
    (z : ℍ) (hz : z ∈ (G[s]).interior root)
    (hGerm : ∀ᶠ y in 𝓝 z, M root y = P₀ y) :
    let E := prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧ (∀ c, EqOn H (M c) K[s;c]) ∧
      ∀ (j : generated B[s]) (z : ℍ), H (j.val • z) = (E j).val • H z := by
  let E := prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
  obtain ⟨f,hf,hEquiv⟩ := exists_moving_length_closed_map
    F hρ hF σ hσ q root hPaths s t M hRoot hM
  obtain ⟨g,hg,_⟩ := exists_moving_length_closed_map
    F hρ hF σ hσ q root hPaths t s N hRoot hN
  have hg' (c : Fin D.components) (j : generated B[t]) (z : ℍ) (hz : z ∈ K[t;c]) :
      g (j.val • z) = (E.symm j).val • N c z := hg c j z hz
  obtain ⟨H,hH,hDeck⟩ := exists_closed_regluing_homeomorph (G[s]) (G[t]) E M N f g
    hM.continuous hN.continuous hM.mapsTo hN.mapsTo hNM hMN hf hg'
    (original_moving_length_closed_germ F hρ hF σ hσ q root hPaths s hRoot)
    (original_moving_length_closed_germ F hρ hF σ hσ q root hPaths t hRoot) hEquiv
  have hClosed (c : Fin D.components) : EqOn H (M c) K[s;c] := by
    intro z hz
    refine (hH z).trans ?_
    simpa only [Subgroup.coe_one,one_smul,map_one] using hf c 1 z hz
  have hOpen : IsOpen ((G[s]).interior root) :=
    (Homeomorph.smul (q root s)).isOpenMap _ isOpen_interior
  have hEq : ∀ᶠ y in 𝓝 z, (H.trans P₀.symm) y = y := by
    filter_upwards [hOpen.mem_nhds hz,hGerm] with y hy hyEq
    change P₀.symm (H y) = y
    rw [hClosed root (subset_closure hy),hyEq,P₀.symm_apply_apply]
  have hIso := plane_isotopicToIdentity_composition
    (isotopicToIdentity_of_eventuallyEq (H.trans P₀.symm) z hEq) hP₀
  have hCancel : (H.trans P₀.symm).trans P₀ = H :=
    Homeomorph.ext fun y => P₀.apply_symm_apply (H y)
  exact ⟨H,hCancel ▸ hIso,hClosed,hDeck⟩

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
