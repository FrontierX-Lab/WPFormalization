import Papers.WP.Proof.Spectral.Cusps.CuspBandLinear
import Papers.WP.Proof.Spectral.Cusps.CuspBandValue
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount
import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspLift
import Papers.WP.Proof.Local.Representation.PSLAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The fixed-band functional uses only the original unoriented peripheral label.
The auxiliary projective frame can be selected independently of the atlas. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Cusps

open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.V5.Local
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount WP.V5.Spectral.ActualFilledNormal
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : CuspAtlas Γ) (j : Fin C.count) (c : PSL2)
    (hc : c * (QuotientGroup.mk (parabolicA 1) : PSL2) * c⁻¹ =
        (QuotientGroup.mk (C.generator j : SL(2, ℝ)) : PSL2) ∨
      c * (QuotientGroup.mk (parabolicA 1) : PSL2) * c⁻¹ =
        (QuotientGroup.mk (C.generator j : SL(2, ℝ)) : PSL2)⁻¹)

include hc

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem projective_cusp_frame :
    ∃ ε a : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x y,
      c • upperPoint x y = C.scaling j • upperPoint (ε * x + a) y := by
  let S : PSL2 := QuotientGroup.mk (C.scaling j)
  let G : PSL2 := QuotientGroup.mk (C.generator j : SL(2, ℝ))
  have hG (z : ℍ) : G • (S • z) = S • ((1 : ℝ) +ᵥ z) := by
    have h := signed_unipotent_action _ _ (generator_inFrame Γ C j) z
    have he := congrArg (fun w : ℍ => C.scaling j • w) h
    simpa only [G, S, Representation.mk_smul, inFrame, mul_smul, smul_inv_smul] using he
  have hGi (z : ℍ) : G⁻¹ • (S • z) = S • ((-1 : ℝ) +ᵥ z) := by
    rw [inv_smul_eq_iff, hG, ← add_vadd, add_neg_cancel, zero_vadd]
  let D := S⁻¹ * c
  let F : ℍ ≃ᵢ ℍ :=
    { toEquiv := ⟨fun z => D • z, fun z => D⁻¹ • z, inv_smul_smul D, smul_inv_smul D⟩
      isometry_toFun := isometry_smul ℍ D }
  have hF (z : ℍ) : S • F z = c • z := by
    change S • ((S⁻¹ * c) • z) = _
    rw [mul_smul, smul_inv_smul]
  have hd : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℍ, F ((1 : ℝ) +ᵥ z) = ε +ᵥ F z := by
    have hp (z : ℍ) : S • F ((1 : ℝ) +ᵥ z) =
        (c * (QuotientGroup.mk (parabolicA 1) : PSL2) * c⁻¹) • (S • F z) := by
      rw [hF, hF, mul_smul, inv_smul_smul, mul_smul]
      exact congrArg (fun w : ℍ => c • w) (Axial.AxisClassification.unipotent_smul 1 z).symm
    rcases hc with h | h
    · refine ⟨1, Or.inl rfl, fun z => MulAction.injective S ?_⟩
      dsimp only
      rw [hp, h]
      exact hG _
    · refine ⟨-1, Or.inr rfl, fun z => MulAction.injective S ?_⟩
      dsimp only
      rw [hp, h]
      exact hGi _
  obtain ⟨ε, hε, hd⟩ := hd
  refine ⟨ε, (F UpperHalfPlane.I).re, hε, fun x y => ?_⟩
  have h := normal_cusp_lift_coordinates F 1 ε (Or.inl rfl) hε hd (upperPoint x y)
  rw [← hF]
  apply congrArg (fun z : ℍ => S • z)
  apply UpperHalfPlane.ext_re_im
  · simpa [upperPoint] using h.2
  · simpa [upperPoint] using h.1

/-- Evaluate the bounded band functional in any normalized projective frame
for the same unoriented primitive peripheral generator. -/
theorem cuspBand_apply {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    cuspBand C j (hf.toLp f) = cuspBandValue Γ c f := by
  obtain ⟨ε, a, hε, hp⟩ := projective_cusp_frame C j c hc
  rw [cuspBand_literal C j hf, cuspBandValue]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have h : 0 < y := zero_lt_one.trans_le hy.1
  let g := fun x => f (horocyclePoint Γ (C.scaling j) x ⟨y, h⟩)
  have hg : Function.Periodic g 1 := fun x => congrArg f (C.periodOne j x ⟨y, h⟩)
  simp only [pullback, dite_eq_left h, hp, horocyclePoint]
  change (∫ x in Icc (0 : ℝ) 1, g x) = ∫ x in Icc (0 : ℝ) 1, g (ε * x + a)
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rcases hε with rfl | rfl
  · simp only [one_mul, intervalIntegral.integral_comp_add_right, zero_add]
    simpa [add_comm 1 a] using hg.intervalIntegral_add_eq 0 a
  · have he (x : ℝ) : -1 * x + a = a - x := by ring
    simp only [he, intervalIntegral.integral_comp_sub_left, sub_zero]
    simpa only [sub_add_cancel, zero_add] using hg.intervalIntegral_add_eq 0 (a - 1)

end WP.V5.Task2.CriticalMoving.Cusps
