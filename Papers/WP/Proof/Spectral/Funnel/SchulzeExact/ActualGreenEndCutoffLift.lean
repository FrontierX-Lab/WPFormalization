import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspGreenComplement
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame

/-! Lift the physical squared localizers to the same embedded cyclic
models. The ordinary cusp uses the very same normalized radial frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original surface cutoff lifts to its chosen open cyclic region,
and vanishes elsewhere on the complete model. -/
def actualGreenEndCutoffLift (V : Set ℍ) (χQ : OrbitSurface Γ → ℝ) : ℍ → ℝ :=
  V.indicator (χQ ∘ OrbitSurface.projection Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_green_end_cutoff_lift
    (H : Subgroup Γ) (V : Set ℍ) (hV : MeasurableSet V)
    (hSat : ∀ h : H, ∀ z, h • z ∈ V ↔ z ∈ V)
    (χQ : OrbitSurface Γ → ℝ) (hχQ : Measurable χQ) (hBound : ∀ q, ‖χQ q‖ ≤ 1) :
    let χ := actualGreenEndCutoffLift V χQ
    Measurable χ ∧ (∀ z, ‖χ z‖ ≤ 1) ∧
      (∀ z ∉ V, χ z = 0) ∧ (∀ h : H, ∀ z, χ (h • z) = χ z) ∧
      ∀ z ∈ V, χ z = χQ (OrbitSurface.projection Γ z) := by
  intro χ
  have hMeas : Measurable χ :=
    (hχQ.comp (OrbitSurface.measurable_projection Γ)).indicator hV
  have hOn z (hz : z ∈ V) : χ z = χQ (OrbitSurface.projection Γ z) :=
    indicator_of_mem hz _
  have hOff z (hz : z ∉ V) : χ z = 0 := indicator_of_notMem hz _
  refine ⟨hMeas,?_,hOff,?_,hOn⟩
  · intro z
    by_cases hz : z ∈ V
    · rw [hOn z hz]
      exact hBound _
    · rw [hOff z hz, norm_zero]
      exact zero_le_one
  · intro h z
    by_cases hz : z ∈ V
    · rw [hOn z hz,hOn (h • z) ((hSat h z).mpr hz)]
      exact congrArg χQ (OrbitSurface.projection_smul Γ (h : Γ) z)
    · rw [hOff z hz,hOff (h • z) (fun hhz => hz ((hSat h z).mp hhz))]

private theorem inv_unipotent_neg_unit : (unipotent (-1))⁻¹ = unipotent 1 := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent (-1)).val = (unipotent 1).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two,unipotent]

/-- The unit frame already used by the original cusp localization admits
its positively oriented primitive generator with the unchanged displaced
region, including when the selected generator must be reversed. -/
theorem exists_class_green_unit_primitive (c : ParabolicCuspClass Γ) :
    ∃ γ : primitiveParabolics Γ,
      Quotient.mk (parabolicCuspSetoid Γ) γ = c ∧
      (inFrame (classUnitFrame Γ c) γ.val = unipotent 1 ∨
        inFrame (classUnitFrame Γ c) γ.val = -unipotent 1) ∧
      ∀ ε, displacementRegion γ.val ε = displacementRegion (cuspClassPrimitive Γ c).val ε := by
  let γ := cuspClassPrimitive Γ c
  let b := cuspClassShift Γ c
  let P := cuspClassFrame Γ c
  let D := diagonal (Real.log |b|)
  have hq : (Quotient.mk (parabolicCuspSetoid Γ) γ : ParabolicCuspClass Γ) = c := Quotient.out_eq c
  have hb : b ≠ 0 := cuspClassShift_ne_zero Γ c
  have hC : inFrame (P*D) γ.val = D⁻¹ * inFrame P γ.val * D := by unfold inFrame; group
  have hWidth : D⁻¹ * unipotent b * D = unipotent (b / |b|) := by
    rw [diagonal_inverse_conjugate_unipotent]
    congr 1
    rw [inv_pow,pow_two,← Real.exp_add,add_halves,Real.exp_log (abs_pos.mpr hb),
      div_eq_mul_inv,mul_comm]
  have hF : inFrame (classUnitFrame Γ c) γ.val = unipotent (b/|b|) ∨
      inFrame (classUnitFrame Γ c) γ.val = -unipotent (b/|b|) := by
    change inFrame (P*D) γ.val = _ ∨ inFrame (P*D) γ.val = _
    rw [hC]
    rcases cuspClassFrame_form Γ c with h | h
    · exact Or.inl (h ▸ hWidth)
    · exact Or.inr (by rw [h,mul_neg,neg_mul,hWidth])
  rcases lt_or_gt_of_ne hb with hn | hp
  · let δ : primitiveParabolics Γ := ⟨γ.val⁻¹,inv_ne_one.mpr γ.property.1,by
      rw [Subgroup.coe_inv,Axial.Uniqueness.trace_inv]
      exact γ.property.2.1,primitive_inverse _ γ.property.2.2⟩
    have hδ : (Quotient.mk (parabolicCuspSetoid Γ) γ : ParabolicCuspClass Γ) =
        Quotient.mk (parabolicCuspSetoid Γ) δ :=
      (parabolicCuspClass_eq_iff Γ γ δ).mpr ⟨1,Or.inr (by simp [δ])⟩
    refine ⟨δ,hδ.symm.trans hq,?_,?_⟩
    · have hSign : b/|b| = -1 := by
        rw [abs_of_neg hn,div_eq_iff (neg_ne_zero.mpr hb)]
        ring
      have hInv : inFrame (classUnitFrame Γ c) δ.val =
          (inFrame (classUnitFrame Γ c) γ.val)⁻¹ := by
        dsimp [δ,inFrame]
        group
      rw [hInv]
      rw [hSign] at hF
      rcases hF with h | h
      · exact Or.inl (h ▸ inv_unipotent_neg_unit)
      · exact Or.inr (by rw [h,specialLinear_inv_neg,inv_unipotent_neg_unit])
    · intro ε
      change displacementRegion (γ.val : SL(2, ℝ))⁻¹ ε = _
      exact displacementRegion_inv _ _
  · have hSign : b/|b| = 1 := by rw [abs_of_pos hp,div_self hb]
    exact ⟨γ,hq,by simpa only [hSign] using hF,fun _ => rfl⟩

/-- A squared cutoff on the actual ordinary cusp has the exact
complete-model Green complement in its unchanged normalized frame. -/
theorem actual_unit_cusp_green_lift_cutout
    (c : ParabolicCuspClass Γ) (γ : primitiveParabolics Γ)
    (hForm : inFrame (classUnitFrame Γ c) γ.val = unipotent 1 ∨
      inFrame (classUnitFrame Γ c) γ.val = -unipotent 1)
    (hRegion : ∀ ε, displacementRegion γ.val ε =
      displacementRegion (cuspClassPrimitive Γ c).val ε)
    (e₀ e₂ : ℝ) (he₂ : 0 < e₂) (he : e₂ ≤ e₀) (he₀ : e₀ ≤ 1 / 4)
    (χQ : OrbitSurface Γ → ℝ) (hχQ : Measurable χQ) (hBound : ∀ q, ‖χQ q‖ ≤ 1)
    (hD : ∀ q ∈ cuspClassRegionAt Γ e₂ c, χQ q = 1)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let P := classUnitFrame Γ c
    let H := Subgroup.zpowers γ.val
    let V := displacementRegion γ.val e₀
    let χ := actualGreenEndCutoffLift V χQ
    let D := (fun z : ℍ => P • z) '' {z : ℍ | z.re ∈ Ico 0 1}
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (z : ℍ) := ∑' n : {n : ℤ // n ≠ 0}, K (dist z (γ.val^(n : ℤ) • z))
    let R := actualCyclicScalarPeriodization H (fun y => χ y^2 * F y)
    let J (z : ℍ) :=
      (∑' d : Set.range (originalCyclicDeckConjugate γ.val), K (dist z (d.val • z))) - R z
    IntegrableOn J (OrbitSurface.fundamentalDomain Γ) ∧
    (∫ z in OrbitSurface.fundamentalDomain Γ,J z) = ∫ x in D,(1 - χ x^2) * F x := by
  intro P H V χ D K F R J
  have hM : MeasurableSet V := (isOpen_displacementRegion γ.val _).measurableSet
  have hSat (h : H) (z : ℍ) : h • z ∈ V ↔ z ∈ V := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change ((h : Γ) : SL(2, ℝ)) • z ∈ V ↔ _
    rw [← hn,Subgroup.coe_zpow]
    exact zpow_mem_displacementRegion γ.val e₀ n z
  obtain ⟨hχ,hB,hOff,hInv,hOn⟩ := actual_green_end_cutoff_lift H V hM hSat χQ hχQ hBound
  have hY : 0 < uniformHeight e₂ := by
    unfold uniformHeight
    exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he₂))
  have hOne (x : ℍ) (hx : uniformHeight e₂ < x.im) : χ (P • x) = 1 := by
    have hA := (classUnitFrame_displacement_iff Γ c (P • x) e₂ he₂).mpr (by
      change uniformHeight e₂ < (P⁻¹ • (P • x)).im
      rwa [inv_smul_smul])
    have hIn : P • x ∈ displacementRegion γ.val e₂ := by rwa [hRegion]
    have hV : P • x ∈ V := (show dist (P • x) ((γ.val : SL(2, ℝ)) • (P • x)) < 2*e₂ from
      hIn).trans_le (mul_le_mul_of_nonneg_left he (by norm_num))
    change actualGreenEndCutoffLift V χQ (P • x) = 1
    rw [hOn _ hV]
    apply hD
    rw [cuspClassRegionAt_representative]
    exact ⟨P • x,hA,rfl⟩
  exact (actual_complete_unit_cusp_green_cutout P γ.val γ.property hForm r w (uniformHeight e₂)
    hr hw hY e₀ he₀ χ hχ hB hOff hInv hOne).2.2

end WP.V5.Spectral.SchulzeExact
