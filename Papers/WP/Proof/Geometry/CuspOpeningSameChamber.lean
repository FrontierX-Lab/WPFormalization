import Papers.WP.Proof.Geometry.CuspOpeningActualCutTransport
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy

/-! The same actual open cap has the same cutoff property on each
of its genuine intrinsic completions, including its singleton waist cut
and its realization inside a larger disjoint star. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.ReferenceCutModel

private theorem has_opening_cutoff_of_same_matrix_group
    (D E : Subgroup SL(2,ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    [DiscreteTopology E] [IsCancelSMul E ℍ] (h : D = E) (K : Set ℍ) (a e : ℝ≥0∞) :
    HasOpeningCutoff D (OrbitSurface.projection D '' K) a e ↔
      HasOpeningCutoff E (OrbitSurface.projection E '' K) a e := by
  subst E
  rfl

/-- The exact native area, weak-energy and whole-frontier condition is
unchanged when the very same ambient open chamber is read from two
actual finite cuts. The transporting deck element is constructed from
one common chamber point. -/
theorem has_opening_cutoff_same_ambient_chamber_iff
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F₁ F₂ : Finset (Classes.Primitive l.group)) (z₁ z₂ : ℍ)
    (hz₁ : z₁ ∈ cutOpen l.group F₁)
    (hΩ : ambientComponentImage l.group F₁ z₁ = ambientComponentImage l.group F₂ z₂)
    (a E : ℝ≥0∞) :
    HasOpeningCutoff (pieceGroup l.group F₁ z₁)
      (OrbitSurface.projection (pieceGroup l.group F₁ z₁) '' pieceDomain l.group F₁ z₁) a E ↔
    HasOpeningCutoff (pieceGroup l.group F₂ z₂)
      (OrbitSurface.projection (pieceGroup l.group F₂ z₂) '' pieceDomain l.group F₂ z₂) a E := by
  let γ := sameImageTransporter l.group F₁ F₂ z₁ z₂ hz₁ hΩ
  let hU := sameImageTransporter_spec l.group F₁ F₂ z₁ z₂ hz₁ hΩ
  let G₁ := cutSurface Gamma l F₁ z₁
  let G₂ := cutSurface Gamma l F₂ z₂
  let L₁ := cutLift Gamma l F₁ z₁
  let L₂ := cutLift Gamma l F₂ z₂
  let K₁ := pieceDomain l.group F₁ z₁
  let K₂ := pieceDomain l.group F₂ z₂
  let C := (l.equivalence γ : PSL2)
  let hC := actual_group_conjugacy Gamma l F₁ F₂ z₁ z₂ γ hU
  let e := completeLiftedConjugacy G₁ G₂ L₁ L₂ C hC
  let _ : IsCancelSMul G₁.val.group ℍ := native_free_of_torsionFree G₁.val.group G₁.property.2
  let _ : IsCancelSMul G₂.val.group ℍ := native_free_of_torsionFree G₂.val.group G₂.property.2
  let _ := lift_discrete G₁.val.group L₁
  let _ := lift_free G₁.val.group L₁
  let _ := lift_discrete G₂.val.group L₂
  let _ := lift_free G₂.val.group L₂
  have h₁ : L₁.group = pieceGroup l.group F₁ z₁ := cutLift_group Gamma l F₁ z₁
  have h₂ : L₂.group = pieceGroup l.group F₂ z₂ := cutLift_group Gamma l F₂ z₂
  have he (z : ℍ) : e (OrbitSurface.projection L₁.group z) =
      OrbitSurface.projection L₂.group ((γ : SL(2,ℝ)) • z) := by
    rw [completeLiftedConjugacy_projection]
    exact congrArg (OrbitSurface.projection L₂.group) (lift_action Gamma.val.group l γ z)
  have hImg : e '' (OrbitSurface.projection L₁.group '' K₁) = OrbitSurface.projection L₂.group '' K₂ := by
    have hMove : (fun z : ℍ => (γ : SL(2,ℝ)) • z) '' K₁ = K₂ :=
      translated_domain l.group F₁ F₂ z₁ z₂ γ hU
    rw [←hMove,image_image,image_image]
    exact image_congr (fun z _ => he z)
  have hK : MeasurableSet (OrbitSurface.projection L₁.group '' K₁) := by
    apply (ConvexDomain.imageDomain_closed L₁.group K₁ ?_ (pieceDomain_closed l.group F₁ z₁)).measurableSet
    intro δ z hz
    let a₀ : pieceGroup l.group F₁ z₁ := ⟨δ.val,h₁ ▸ δ.property⟩
    exact pieceDomain_invariant l.group F₁ z₁ a₀ z hz
  have hCut := has_opening_cutoff_conjugate_iff L₁.group L₂.group e (γ : SL(2,ℝ)) he
    (completeLiftedConjugacy_measurePreserving G₁ G₂ L₁ L₂ C hC)
    (OrbitSurface.projection L₁.group '' K₁) hK a E
  rw [hImg] at hCut
  have hS := has_opening_cutoff_of_same_matrix_group L₁.group _ h₁ K₁ a E
  have hT := has_opening_cutoff_of_same_matrix_group L₂.group _ h₂ K₂ a E
  exact hS.symm.trans (hCut.symm.trans hT)

end WP.V5.CuspOpening
