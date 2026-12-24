import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEmbeddedCyclicCutout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenProfileMeasurable
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Geometry.ParabolicPreciseInvariance
import Papers.WP.Proof.Geometry.DisjointParabolicCusps

/-! The embedded complete cyclic cutout for the original Green profile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualTraceDeterministic
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)} (H : Subgroup Γ)

/-- The actual SL power description of an embedded end supplies exactly
the cyclic fibre property for its subgroup of the original deck. -/
theorem actual_zpowers_cutout_fibres
    (γ : Γ) (V : Set ℍ)
    (hV : ∀ x ∈ V, ∀ y ∈ V,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
        ∃ n : ℤ, (γ : SL(2, ℝ))^n • x = y) :
    ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y := by
  intro x hx y hy he
  obtain ⟨n,hn⟩ := hV x hx y hy he
  refine ⟨⟨γ^n,Subgroup.zpow_mem_zpowers γ n⟩,?_⟩
  change (((γ^n : Γ) : SL(2, ℝ)) • x) = y
  simpa only [Subgroup.coe_zpow] using hn

/-- An actual primitive parabolic displacement end has precisely its
own cyclic fibres in the original quotient. -/
theorem original_parabolic_displacement_cutout_fibres [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (ε : ℝ) (hε : ε ≤ 1/4) :
    let V := displacementRegion γ ε
    ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y := by
  intro V
  apply actual_zpowers_cutout_fibres γ V
  intro x hx y hy he
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
  have hGy : (g : SL(2, ℝ)) • x ∈ V := hg.symm ▸ hy
  obtain ⟨n,hn⟩ := parabolic_identification_is_power Γ γ hγ.1 hγ.2.1 hγ.2.2 ε hε g x hx hGy
  refine ⟨n,?_⟩
  change (g : SL(2, ℝ)) • x = y at hg
  rwa [hn,Subgroup.coe_zpow] at hg

/-- Every actual positive repetition of a primitive hyperbolic waist
uses the centralizer of its original marked cyclic subgroup. -/
theorem original_hyperbolic_repetition_centralizer [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ m : ℕ, 2 ≤ m → g^m ≠ γ) (k : ℕ) (hk : 0 < k) :
    Subgroup.centralizer ({γ^k} : Set Γ) = Subgroup.zpowers γ := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff,Subgroup.mem_zpowers_iff]
  exact (commute_iff_zpow_of_primitive_root Γ (γ^k) γ hγ hPrim k hk rfl g).trans
    (exists_congr (fun _ => eq_comm))

private theorem actual_cyclic_class_cosets_abs_summable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (hH : Subgroup.centralizer ({a} : Set Γ) = H) (r : ℝ) (hr : 1 < r) (z : ℍ) :
    Summable (fun q : Γ ⧸ H =>
      ‖(freeHyperbolicGreenProfile (r : ℂ) (dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z)))).re‖) := by
  let j (q : Γ ⧸ H) := q.out*a*q.out⁻¹
  have hJ : Function.Injective j := by
    intro q t hEq
    have hMem : q.out⁻¹ * t.out ∈ H := by
      apply (congrArg (fun U : Subgroup Γ => q.out⁻¹ * t.out ∈ U) hH).mp
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      calc
        (q.out⁻¹*t.out)*a = q.out⁻¹*(t.out*a*t.out⁻¹)*t.out := by group
        _ = q.out⁻¹*(q.out*a*q.out⁻¹)*t.out :=
          congrArg (fun d : Γ => q.out⁻¹*d*t.out) hEq.symm
        _ = a*(q.out⁻¹*t.out) := by group
    have hOut : (QuotientGroup.mk q.out : Γ ⧸ H) = QuotientGroup.mk t.out :=
      QuotientGroup.eq.mpr hMem
    simpa only [QuotientGroup.out_eq'] using hOut
  have hS := (actual_free_green_lift_abs_summable Γ r hr z z).comp_injective hJ
  apply hS.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro q
  have hd (q : Γ ⧸ H) : dist z (j q • z) =
      dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z)) := by
    change dist z ((q.out*a*q.out⁻¹) • z) = _
    rw [mul_smul,mul_smul]
    calc
      _ = dist (q.out • (q.out⁻¹ • z)) (q.out • (a • (q.out⁻¹ • z))) := by rw [smul_inv_smul]
      _ = _ := (OrbitSurface.isometry_action Γ q.out).dist_eq _ _
  change _ ≤ ‖freeHyperbolicGreenProfile (r : ℂ) (dist z (j q • z))‖
  rw [hd]
  simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm
    (freeHyperbolicGreenProfile (r : ℂ) (dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z))))

/-- At real initial arguments, a true original conjugacy class minus its
single embedded cyclic end cutoff equals the integrable complete-model
complement. This applies to each actual nonzero primitive cusp or waist
repetition whose centralizer is the corresponding cyclic group. -/
theorem actual_original_green_class_complete_minus_cutout
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (hH : Subgroup.centralizer ({a} : Set Γ) = H)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (V : Set ℍ) (hV : ∀ x ∈ V, ∀ y ∈ V,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → ∃ h : H, h • x = y)
    (χ : ℍ → ℝ) (hχ : Measurable χ) (hBound : ∀ x, ‖χ x‖ ≤ 1)
    (hOff : ∀ x ∉ V, χ x = 0) (hInv : ∀ h : H, ∀ x, χ (h • x) = χ x)
    (t : Set ℍ) (ht : IsFundamentalDomain H t volume)
    (hInt : IntegrableOn (fun x => (1 - χ x^2) *
      ((freeHyperbolicGreenProfile (r : ℂ) (dist x (a • x))).re -
      (freeHyperbolicGreenProfile (w : ℂ) (dist x (a • x))).re)) t) :
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (z : ℍ) := K (dist z (a • z))
    let R := actualCyclicScalarPeriodization H (fun y => χ y^2 * F y)
    let J (z : ℍ) := (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}, K (dist z (d.val • z))) - R z
    (∀ x ∈ V, ∀ z : ℍ, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      R z = χ x^2 * F x) ∧
    (∀ z : ℍ, OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → R z = 0) ∧
    IntegrableOn J (OrbitSurface.fundamentalDomain Γ) ∧
    (∫ z in OrbitSurface.fundamentalDomain Γ, J z) = ∫ x in t, (1 - χ x^2) * F x := by
  intro K F R J
  have hK : Measurable K :=
    (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable r hr)).sub
      (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable w hw))
  have hF : Measurable F := hK.comp
    (continuous_id.dist (continuous_const_smul (a : SL(2, ℝ)))).measurable
  have hFInv (g : H) (z : ℍ) : F (g • z) = F z := by
    have hm : (g : Γ) ∈ Subgroup.centralizer ({a} : Set Γ) := by rw [hH]; exact g.property
    have hC := Subgroup.mem_centralizer_singleton_iff.mp hm
    change K (dist ((g : Γ) • z) (a • ((g : Γ) • z))) = F z
    rw [← mul_smul,← hC,mul_smul,(OrbitSurface.isometry_action Γ (g : Γ)).dist_eq]
  have hAbs (z : ℍ) : Summable (fun q : Γ ⧸ H => ‖F (q.out⁻¹ • z)‖) :=
    ((actual_cyclic_class_cosets_abs_summable H a hH r hr z).add
      (actual_cyclic_class_cosets_abs_summable H a hH w hw z)).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hGeometric (z : ℍ) :
      (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}, K (dist z (d.val • z))) =
        actualCyclicScalarPeriodization H F z := by
    have h := deck_conjugacy_class_tsum_cosets Γ a K z
    rw [hH] at h
    exact h
  refine ⟨fun x hx z he => (actual_embedded_cyclic_cutout_readout H V hV χ F hOff hInv hFInv z).1 x hx he,
    fun z hz => (actual_embedded_cyclic_cutout_readout H V hV χ F hOff hInv hFInv z).2 hz,?_⟩
  have hJ : J = fun z => actualCyclicScalarPeriodization H F z - R z := by
    funext z
    dsimp only [J]
    rw [hGeometric]
  rw [hJ]
  exact actual_cyclic_complete_minus_cutout_integral H χ F hχ hF hBound hInv hFInv hAbs t ht hInt

end WP.V5.Spectral.SchulzeExact
