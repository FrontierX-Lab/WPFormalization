import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedGreenEndCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualZeroMarkedOuterCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCutoffCoreSquare

/-! The actual pinched cusp supports the same nested signed-area
transitions as the positive short-waist funnel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

local instance : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
local instance : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0

private theorem zero_marked_outer_of_cap (A B : ℝ) (hBA : B < A) (hA : A ≤ 2 * Real.sinh (1 / 4))
    (J : OrbitSurface (sourceGroup 0) → ℝ)
    (hRead : let Γ := sourceGroup 0
      let γ := originalPinchedCuspPrimitive
      let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) γ
      ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4),
        J (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (-A) (-B)
          (-1 / ((classUnitFrame Γ c)⁻¹ • x).im))
    (a t : ℝ) (ha : 0 < a) :
    actualGreenEndCutoffLift (displacementRegion originalPinchedCuspPrimitive.val (1 / 4))
      J (literalPinchingWorldPoint 0 a t le_rfl ha) = physicalEndExteriorCutoff (-A) (-B) (-a) := by
  apply actual_marked_endpoint_green_cutoff_complete_stable_area (1/4) (by norm_num)
    J _ a t ha hRead
  intro b hb hB
  have hHeight : 0 < uniformHeight (1 / 4) := by unfold uniformHeight; positivity
  have hInv : (uniformHeight (1 / 4))⁻¹ ≤ b := by
    simpa only [inv_inv] using (inv_le_inv₀ hHeight (inv_pos.mpr hb)).mpr hB
  have hBase : (uniformHeight (1 / 4))⁻¹ = 2 * Real.sinh (1 / 4) := by
    simp only [uniformHeight,one_div,inv_inv]
  exact (physical_end_cutoffs_left (neg_lt_neg hBA)
    (neg_le_neg ((hA.trans_eq hBase.symm).trans hInv))).1

/-- The exact new ordinary-width marked cusp has the two prescribed
outer multipliers on the support of its original squared observer. -/
theorem exists_actual_original_zero_marked_green_nesting
    (J : OrbitSurface (sourceGroup 0) → ℝ) :
    let Γ := sourceGroup 0
    let V := displacementRegion originalPinchedCuspPrimitive.val (1 / 4)
    let p := fun x : {a : ℝ // 0 < a} × ℝ =>
      literalPinchingWorldPoint 0 x.1.val x.2 le_rfl x.1.property
    let r := fun x : {a : ℝ // 0 < a} × ℝ => -x.1.val
    tsupport J ⊆ OrbitSurface.projection Γ '' V →
    (∀ x, actualGreenEndCutoffLift V J (p x) =
      physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64)) (r x)) →
    Nonempty (ActualNestedGreenEndCutoffs Γ V J p r
      (-(3 / 32)) (-(5 / 64)) (-(5 / 32)) (-(1 / 8))) := by
  intro Γ V p r hJ hRead
  let γ := originalPinchedCuspPrimitive
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) γ
  let δ := cuspClassPrimitive Γ c
  have hRegion : cuspClassRegionAt Γ (1 / 4) c = OrbitSurface.projection Γ '' V := by
    rw [cuspClassRegionAt_representative]
    have h : (Quotient.mk (parabolicCuspSetoid Γ) γ : ParabolicCuspClass Γ) =
        Quotient.mk (parabolicCuspSetoid Γ) δ := (Quotient.out_eq c).symm
    exact (cuspRegion_eq_of_conjugate_or_inverse Γ (1/4) γ.val δ.val
      ((parabolicCuspClass_eq_iff Γ γ δ).mp h)).symm
  have hCap : (5 / 32 : ℝ) ≤ 2 * Real.sinh (1 / 4) := by
    linarith [Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  obtain ⟨κ,X,⟨hκ,hκS,hκD,hκR⟩,⟨hX,hXS,hXD,hXR⟩,hκX⟩ :=
    exists_actual_nested_zero_marked_green_cutoffs Γ c
  have hReadκ (x : {a : ℝ // 0 < a} × ℝ) :
      actualGreenEndCutoffLift V κ (p x) =
        physicalEndExteriorCutoff (-(3 / 32)) (-(5 / 64)) (r x) :=
    zero_marked_outer_of_cap (3/32) (5/64) (by norm_num)
      ((by norm_num : (3 / 32 : ℝ) ≤ 5 / 32).trans hCap) κ hκR x.1.val x.2 x.1.property
  refine ⟨⟨κ,X,hκ,hX,hκS.trans hRegion.subset,hXS.trans hRegion.subset,hκD,hXD,?_,hκX,hReadκ,?_⟩⟩
  · have hp : V ⊆ range p := by
      intro z _
      obtain ⟨a,t,ha,hz,_⟩ := literal_marked_endpoint_stable_point_surjective z
      exact ⟨(⟨a,ha⟩,t),hz⟩
    exact actual_green_cutoff_one_on_inner_support_of_complete_readout Γ V p hp r _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) J κ hκ hJ hRead hReadκ
  · exact fun x => zero_marked_outer_of_cap (5/32) (1/8) (by norm_num) hCap X hXR
      x.1.val x.2 x.1.property

end WP.V5.Spectral.SchulzeExact
