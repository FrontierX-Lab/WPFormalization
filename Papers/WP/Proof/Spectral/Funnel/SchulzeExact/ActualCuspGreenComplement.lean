import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenProfileMeasurable
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCyclicGreenCutout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelBound
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.CuspCyclicDomain
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicStripIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The complete ordinary cusp model has an integrable relative
nonidentity Green complement after its deep end is cut out. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.ActualTraceDeterministic
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)}

private theorem unit_cusp_period_diagonal (P : SL(2, ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (x : ℍ) (n : ℤ) :
    2 * (Real.cosh (dist (P • x) (γ^n • (P • x))) - 1) = ((n : ℝ) / x.im)^2 := by
  change 2 * (Real.cosh (dist (P • x) (((γ^n : Γ) : SL(2, ℝ)) • (P • x))) - 1) = _
  rw [Subgroup.coe_zpow, framed_parabolic_zpow P γ 1 hForm, mul_one,
    (isometry_smul ℍ P).dist_eq, UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
  field_simp [x.im_pos.ne']
  ring

private theorem unit_cusp_diagonal_power_bound (P : SL(2, ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (r Y : ℝ) (hr : 1 < r) (hY : 0 < Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℍ, x.im ≤ Y →
      let G (n : {n : ℤ // n ≠ 0}) := (freeHyperbolicGreenProfile (r : ℂ)
        (dist (P • x) (γ^(n : ℤ) • (P • x)))).re
      Summable (fun n => ‖G n‖) ∧ (∑' n, ‖G n‖) ≤ M * x.im^(2*r) := by
  let W (n : {n : ℤ // n ≠ 0}) := |(n.val : ℝ)| ^ (-(2*r))
  have hW : Summable W := (Real.summable_abs_int_rpow (show 1 < 2*r by linarith)).comp_injective
    Subtype.val_injective
  have hW₀ (n : {n : ℤ // n ≠ 0}) : 0 ≤ W n := Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨C,hC,hBound⟩ := free_hyperbolic_resolvent_kernel_power_bound r r ((Y⁻¹)^2)
    (zero_lt_one.trans hr) (sq_pos_of_pos (inv_pos.mpr hY))
  refine ⟨C * (∑' n,W n),mul_nonneg hC (tsum_nonneg hW₀),?_⟩
  intro x hx G
  let y := x.im
  have hy : 0 < y := x.im_pos
  have hTerm (n : {n : ℤ // n ≠ 0}) : ‖G n‖ ≤ (C*y^(2*r)) * W n := by
    have hN : (1 : ℝ) ≤ |(n.val : ℝ)| := by exact_mod_cast Int.one_le_abs n.property
    have hLe : Y⁻¹ ≤ |(n.val : ℝ)| / y := by
      apply (le_div_iff₀ hy).mpr
      calc
        _ = y / Y := by rw [div_eq_mul_inv,mul_comm]
        _ ≤ 1 := (div_le_one hY).mpr hx
        _ ≤ _ := hN
    have hArg : (Y⁻¹)^2 ≤ ((n.val : ℝ)/y)^2 := by
      calc
        _ ≤ (|(n.val : ℝ)|/y)^2 :=
          (sq_le_sq₀ (inv_nonneg.mpr hY.le) (div_nonneg (abs_nonneg _) hy.le)).mpr hLe
        _ = _ := by rw [div_pow,div_pow,sq_abs]
    have hRadial : ‖G n‖ ≤ ‖freeHyperbolicResolventKernel (r : ℂ) (((n.val : ℝ)/y)^2)‖ := by
      calc
        _ ≤ ‖freeHyperbolicGreenProfile (r : ℂ) (dist (P • x) (γ^n.val • (P • x)))‖ := by
          simpa only [Real.norm_eq_abs,G] using Complex.abs_re_le_norm
            (freeHyperbolicGreenProfile (r : ℂ) (dist (P • x) (γ^n.val • (P • x))))
        _ = _ := by
          change ‖freeHyperbolicResolventKernel (r : ℂ)
            (2 * (Real.cosh (dist (P • x) (γ^n.val • (P • x))) - 1))‖ = _
          rw [unit_cusp_period_diagonal P γ hForm x n.val]
    refine hRadial.trans ((hBound (r : ℂ) _ (by simp) (by simp) hArg).trans_eq ?_)
    calc
      _ = C * ((|(n.val : ℝ)|/y)^2)^(-r) := by rw [div_pow,div_pow,sq_abs]
      _ = C * (|(n.val : ℝ)|/y)^(-(2*r)) := by
        rw [← Real.rpow_natCast_mul (div_nonneg (abs_nonneg _) hy.le)]
        congr 2
        push_cast
        ring
      _ = _ := by
        unfold W
        rw [Real.div_rpow (abs_nonneg _) hy.le, Real.rpow_neg hy.le, div_inv_eq_mul]
        ring
  have hs : Summable (fun n => ‖G n‖) :=
    (hW.mul_left (C*y^(2*r))).of_nonneg_of_le (fun _ => norm_nonneg _) hTerm
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' n, (C*y^(2*r)) * W n := hs.tsum_le_tsum hTerm (hW.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

set_option maxHeartbeats 650000 in
/-- A bounded cutoff that is one at sufficiently large height leaves
an absolutely integrable signed complement on the complete original
unit-width parabolic model. The period strip is the literal one from
the original deck and its Poincaré measure. -/
theorem actual_unit_cusp_green_complement_integrable
    (P : SL(2, ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (r w Y : ℝ) (hr : 1 < r) (hw : 1 < w) (hY : 0 < Y)
    (χ : ℍ → ℝ) (hχ : Measurable χ) (hBound : ∀ z, ‖χ z‖ ≤ 1)
    (hOne : ∀ x : ℍ, Y < x.im → χ (P • x) = 1) :
    let F (z : ℍ) := ∑' n : {n : ℤ // n ≠ 0},
      ((freeHyperbolicGreenProfile (r : ℂ) (dist z (γ^(n : ℤ) • z))).re -
        (freeHyperbolicGreenProfile (w : ℂ) (dist z (γ^(n : ℤ) • z))).re)
    IntegrableOn (fun z => (1 - χ z^2) * F z)
      ((fun z : ℍ => P • z) '' {z : ℍ | z.re ∈ Ico 0 1}) := by
  intro F
  let S := {z : ℍ | z.re ∈ Ico 0 1}
  let T := {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y}
  let D := (fun z : ℍ => P • z) '' S
  let J (z : ℍ) := (1 - χ z^2) * F z
  let B (y : ℝ) (s : ℝ) := y^(2*s)
  have hEmb : MeasurableEmbedding (fun z : ℍ => P • z) := (Homeomorph.smul P).measurableEmbedding
  have hPres : MeasurePreserving (fun z : ℍ => P • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hPr : MeasurePreserving (fun z : ℍ => P • z)
      ((volume : Measure ℍ).restrict S) (volume.restrict D) := by
    refine ⟨hEmb.measurable,?_⟩
    have he := hEmb.restrict_map (volume : Measure ℍ) D
    rw [hPres.map_eq,show (fun z : ℍ => P • z) ⁻¹' D = S from
      preimage_image_eq _ hEmb.injective] at he
    exact he.symm
  apply (hPr.integrable_comp_emb hEmb).mp
  obtain ⟨R,hR,hRowR⟩ := unit_cusp_diagonal_power_bound P γ hForm r Y hr hY
  obtain ⟨W,hW,hRowW⟩ := unit_cusp_diagonal_power_bound P γ hForm w Y hw hY
  let f (y : ℝ) := R * B y r + W * B y w
  have hfi (s : ℝ) (hs : 1 < s) :
      IntegrableOn (fun y : ℝ => B y s / y^2) (Ioc 0 Y) := by
    have hp₀ : IntegrableOn (fun y : ℝ => y^(2*s-2)) (Ioo 0 Y) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2*s-2) hY).mpr
        (by linarith : -1 < 2*s-2)
    have hp : IntegrableOn (fun y : ℝ => y^(2*s-2)) (Ioc 0 Y) volume :=
      hp₀.congr_set_ae Ioo_ae_eq_Ioc.symm
    apply hp.congr_fun _ measurableSet_Ioc
    intro y hy
    exact Real.rpow_sub_natCast hy.1.ne' (2*s) 2
  have hI : IntegrableOn (fun y => f y / y^2) (Ioc 0 Y) := by
    have hf : (fun y => f y / y^2) =
        ((fun y : ℝ => R * (B y r / y^2)) + fun y : ℝ => W * (B y w / y^2)) := by
      funext y
      simp only [f,add_div,mul_div_assoc,Pi.add_apply]
    rw [hf]
    exact ((hfi r hr).const_mul R).add ((hfi w hw).const_mul W)
  have hfMeas : Measurable f := by unfold f B; fun_prop
  have hMajor := (width_one_strip_height_integral f hfMeas Y hI).1
  have hFmeas : Measurable F := by
    apply Measurable.tsum
    intro n
    have hD : Measurable (fun x : ℍ => dist x ((γ^(n : ℤ) : Γ) • x)) :=
      (continuous_id.dist (continuous_const_smul ((γ^(n : ℤ) : Γ) : SL(2,ℝ)))).measurable
    exact (Complex.continuous_re.measurable.comp
      ((free_hyperbolic_green_profile_measurable r hr).comp hD)).sub
      (Complex.continuous_re.measurable.comp ((free_hyperbolic_green_profile_measurable w hw).comp hD))
  have hJmeas : Measurable (J ∘ fun z : ℍ => P • z) :=
    ((measurable_const.sub (hχ.pow_const 2)).mul hFmeas).comp hEmb.measurable
  have hT : MeasurableSet T :=
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      (measurableSet_Iic.preimage UpperHalfPlane.continuous_im.measurable)
  have hOn : IntegrableOn (J ∘ fun z : ℍ => P • z) T := by
    apply hMajor.mono' hJmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hT] with x hx
    obtain ⟨hSR,hBR⟩ := hRowR x hx.2
    obtain ⟨hSW,hBW⟩ := hRowW x hx.2
    let G (s : ℝ) (n : {n : ℤ // n ≠ 0}) :=
      (freeHyperbolicGreenProfile (s : ℂ) (dist (P • x) (γ^(n : ℤ) • (P • x)))).re
    have hB : ‖F (P • x)‖ ≤ f x.im := by
      change ‖∑' n, (G r n - G w n)‖ ≤ _
      rw [hSR.of_norm.tsum_sub hSW.of_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_tsum_le_tsum_norm hSR).trans hBR) ((norm_tsum_le_tsum_norm hSW).trans hBW))
    have hSq : χ (P • x)^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hBound (P • x))
    change ‖(1 - χ (P • x)^2) * F (P • x)‖ ≤ f x.im
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hSq)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (sq_nonneg _))).trans hB
  have hDiff : MeasurableSet (S \ T) := by
    exact (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).diff hT
  have hOff : IntegrableOn (J ∘ fun z : ℍ => P • z) (S \ T) := by
    apply integrableOn_zero.congr_fun _ hDiff
    intro x hx
    have hxY : Y < x.im := lt_of_not_ge (fun hn => hx.2 ⟨hx.1,hn⟩)
    change (0 : ℝ) = (1 - χ (P • x)^2) * F (P • x)
    rw [hOne x hxY,one_pow,sub_self,zero_mul]
  apply (hOn.union hOff).mono_set
  intro x hx
  by_cases hxt : x ∈ T
  · exact Or.inl hxt
  · exact Or.inr ⟨hx,hxt⟩


/-- The actual primitive cusp contribution with the original embedded
cutoff removed is the integrable complementary trace in the complete
unit-width model. The same model is used at the two initial spectral
arguments. -/
theorem actual_complete_unit_cusp_green_cutout [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (r w Y : ℝ) (hr : 1 < r) (hw : 1 < w) (hY : 0 < Y)
    (ε : ℝ) (hε : ε ≤ 1/4)
    (χ : ℍ → ℝ) (hχ : Measurable χ) (hBound : ∀ z, ‖χ z‖ ≤ 1)
    (hOff : ∀ z ∉ displacementRegion γ ε, χ z = 0)
    (hInv : ∀ h : Subgroup.zpowers γ, ∀ z, χ (h • z) = χ z)
    (hOne : ∀ x : ℍ, Y < x.im → χ (P • x) = 1) :
    let H := Subgroup.zpowers γ
    let V := displacementRegion γ ε
    let D := (fun z : ℍ => P • z) '' {z : ℍ | z.re ∈ Ico 0 1}
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (z : ℍ) := ∑' n : {n : ℤ // n ≠ 0}, K (dist z (γ^(n : ℤ) • z))
    let R := actualCyclicScalarPeriodization H (fun y => χ y^2 * F y)
    let J (z : ℍ) :=
      (∑' d : Set.range (originalCyclicDeckConjugate γ), K (dist z (d.val • z))) - R z
    (∀ x ∈ V, ∀ z : ℍ, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      R z = χ x^2 * F x) ∧
    (∀ z : ℍ, OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → R z = 0) ∧
    IntegrableOn J (OrbitSurface.fundamentalDomain Γ) ∧
    (∫ z in OrbitSurface.fundamentalDomain Γ, J z) = ∫ x in D, (1 - χ x^2) * F x := by
  intro H V D K F R J
  obtain ⟨hPow,hCent,hNormal⟩ := original_unit_cusp_cyclic_power_data γ hγ P hForm
  exact actual_complete_cyclic_green_cutout γ hPow hCent hNormal r w hr hw V
    (original_parabolic_displacement_cutout_fibres γ hγ ε hε)
    χ hχ hBound hOff hInv D (cusp_full_period_fundamentalDomain P γ hForm)
    (actual_unit_cusp_green_complement_integrable P γ hForm r w Y hr hw hY χ hχ hBound hOne)

end WP.V5.Spectral.SchulzeExact
