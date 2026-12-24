import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCyclicGreenCutout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWaistGreenSubtraction
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalParabolicGreenModel

/-! The complete original hyperbolic cyclic Green integral, with all
signed repetitions and the exact physical complement of an embedded cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Spectral.ModelZeta
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact

private abbrev NonzeroPeriod := {n : ℤ // n ≠ 0}

private def signedPeriod : ℕ ⊕ ℕ ≃ NonzeroPeriod :=
  Equiv.ofBijective
    (Sum.elim (fun k => ⟨(k : ℤ) + 1,by omega⟩) (fun k => ⟨-((k : ℤ) + 1),by omega⟩))
    (by
      constructor
      · intro a b h
        have he := congrArg Subtype.val h
        rcases a with k | k <;> rcases b with l | l <;>
          simp only [Sum.elim_inl,Sum.elim_inr] at he
        · congr 1
          omega
        · omega
        · omega
        · congr 1
          omega
      · rintro ⟨n,hn⟩
        by_cases hp : 0 < n
        · refine ⟨Sum.inl (n - 1).toNat,Subtype.ext ?_⟩
          change ((n - 1).toNat : ℤ) + 1 = n
          omega
        · refine ⟨Sum.inr (-n - 1).toNat,Subtype.ext ?_⟩
          change -(((-n - 1).toNat : ℤ) + 1) = n
          omega)

private theorem cyclic_power_inverse_distance (A : SL(2, ℝ)) (z : ℍ) (k : ℤ) :
    dist z (A^(-k) • z) = dist z (A^k • z) := by
  rw [zpow_neg,← (isometry_smul ℍ (A^k)).dist_eq z ((A^k)⁻¹ • z),smul_inv_smul,dist_comm]

private theorem integral_positive_cyclic_green_bound (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (r : ℝ) (hr : 1 < r) :
    let _ := cyclic_discreteTopology A hA
    let _ := cyclic_isCancelSMul A hA
    Summable (fun k : ℕ =>
      ‖∫ x, cyclicHyperbolicGreenKernel A hA r (k + 1) x
          ∂OrbitSurface.area (Subgroup.zpowers A)‖) := by
  dsimp only
  let : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
  let : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
  let L := translationLength A
  have hL : 0 < L := translationLength_pos A hA
  have hd : 0 < 2*r - 1 := by linarith
  let q := Real.exp (-r*L)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by
    have h := mul_pos (zero_lt_one.trans hr) hL
    linarith)
  have hGeom : Summable (fun k : ℕ => q^(k+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le hq)
  let c := L / ((2*r - 1)*(1 - Real.exp (-L)))
  apply (hGeom.mul_left c).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  let v := ((k+1 : ℕ) : ℝ)*L
  have hv : L ≤ v := by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    dsimp only [v]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hL.le
  have hDen := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL))
  have hDen' : (1 - Real.exp (-L)) ≤ 1 - Real.exp (-v) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hv)) _
  have hP := actual_hyperbolic_green_euler_repetition A hA r hr (k+1) (by omega)
  dsimp only at hP
  have hEq :
      ‖∫ x, cyclicHyperbolicGreenKernel A hA r (k+1) x ∂OrbitSurface.area (Subgroup.zpowers A)‖ =
        L * Real.exp (-r*v) / (1 - Real.exp (-v)) / (2*r - 1) := by
    have hh := congrArg norm hP
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg hL.le (Real.exp_pos _).le)
        (hDen.le.trans hDen'))] at hh
    exact (eq_div_iff hd.ne').mpr (by rw [mul_comm]; exact hh)
  have hExp : Real.exp (-r*v) = q^(k+1) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [v]
    ring
  rw [hEq,hExp]
  calc
    _ ≤ L * q^(k+1) / (1 - Real.exp (-L)) / (2*r - 1) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left
          (mul_nonneg hL.le (pow_nonneg (Real.exp_pos _).le _)) hDen hDen') hd.le
    _ = c * q^(k+1) := by
      unfold c
      field_simp [hDen.ne',hd.ne']

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 950000 in
-- The signed-period reindex and restricted Bochner integral use different lifted models.
/-- The full real cyclic row on its true original measurable domain is
Bochner integrable, and its integral is the sum of the two orientations. -/
theorem actual_complete_hyperbolic_cyclic_green_integral
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (r : ℝ) (hr : 1 < r) :
    let A := (γ : SL(2, ℝ))
    let H := Subgroup.zpowers A
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let _ : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
    let _ : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
    let D := OrbitSurface.fundamentalDomain H
    let F (z : ℍ) := ∑' n : NonzeroPeriod,
      (freeHyperbolicGreenProfile (r : ℂ) (dist z (γ^(n : ℤ) • z))).re
    IntegrableOn F D ∧
      (∫ z in D,F z) = (2*∑' k : ℕ,
        ∫ x, cyclicHyperbolicGreenKernel A hγ r (k+1) x ∂OrbitSurface.area H).re := by
  intro A H hH hDisc hFree D F
  let J (k : ℕ) (q : OrbitSurface H) := cyclicHyperbolicGreenKernel A hγ r (k+1) q
  let P (k : ℕ) (z : ℍ) := (J k (OrbitSurface.projection H z)).re
  let G (z : ℍ) (n : NonzeroPeriod) :=
    (freeHyperbolicGreenProfile (r : ℂ) (dist z (γ^(n : ℤ) • z))).re
  have hJ (k : ℕ) : Integrable (J k) (OrbitSurface.area H) :=
    (actual_hyperbolic_green_orbital_row A hγ r hr (k+1) (by omega)).1
  have hMP : MeasurePreserving (OrbitSurface.projection H) (volume.restrict D)
      (OrbitSurface.area H) :=
    ⟨OrbitSurface.measurable_projection H,
      (OrbitSurface.area_eq_map_restrict H (OrbitSurface.isFundamentalDomain H)).symm⟩
  have hP (k : ℕ) : IntegrableOn (P k) D := by
    have hMeas := hMP.map_eq.symm ▸ (hJ k).re.aestronglyMeasurable
    exact (integrable_map_measure hMeas hMP.measurable.aemeasurable).mp
      (hMP.map_eq.symm ▸ (hJ k).re)
  have hPIntegral (k : ℕ) : (∫ z in D,P k z) = (∫ q,J k q ∂OrbitSurface.area H).re := by
    have hMap := (integral_map hMP.measurable.aemeasurable
      (hMP.map_eq.symm ▸ (hJ k).re.aestronglyMeasurable)).symm
    rw [hMP.map_eq] at hMap
    exact hMap.trans (integral_re (hJ k))
  have hGPositivePeriod (z : ℍ) (k : ℕ) : G z (signedPeriod (.inl k)) = P k z := by
    dsimp only [P,J,G,signedPeriod,Equiv.ofBijective_apply,Sum.elim_inl]
    rw [cyclic_hyperbolic_green_projection]
    change (freeHyperbolicGreenProfile (r : ℂ) (dist z (A^((k : ℤ)+1) • z))).re = _
    rw [← Nat.cast_add_one,zpow_natCast]
  have hGNegativePeriod (z : ℍ) (k : ℕ) : G z (signedPeriod (.inr k)) = P k z := by
    dsimp only [P,J,G,signedPeriod,Equiv.ofBijective_apply,Sum.elim_inr]
    rw [cyclic_hyperbolic_green_projection]
    change (freeHyperbolicGreenProfile (r : ℂ) (dist z (A^(-((k : ℤ)+1)) • z))).re = _
    rw [cyclic_power_inverse_distance,← Nat.cast_add_one,zpow_natCast]
  have hPow := (original_hyperbolic_cyclic_power_data γ hγ hPrim).1
  have hGpos (z : ℍ) (n : NonzeroPeriod) : 0 ≤ G z n := by
    apply free_hyperbolic_green_profile_re_nonneg r _ hr
    apply dist_pos.mpr
    intro h
    have hFix : γ^(n : ℤ) • z = (1 : Γ) • z := by simpa only [one_smul] using h.symm
    have hN : γ^(n : ℤ) = γ^(0 : ℤ) := by
      rw [zpow_zero]
      exact IsCancelSMul.right_cancel _ _ z hFix
    exact n.property (hPow hN)
  have hPpos (k : ℕ) (z : ℍ) : 0 ≤ P k z := hGPositivePeriod z k ▸ hGpos z (signedPeriod (.inl k))
  have hSumC : Summable (fun k : ℕ => ‖∫ q,J k q ∂OrbitSurface.area H‖) :=
    integral_positive_cyclic_green_bound A hγ r hr
  have hSum : Summable (fun k : ℕ => ∫ z in D,‖P k z‖) := by
    apply hSumC.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro k
    have hn : (fun z => ‖P k z‖) = P k := funext (fun z => Real.norm_of_nonneg (hPpos k z))
    rw [hn,hPIntegral]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hENN : (∑' k : ℕ,∫⁻ z in D, ‖P k z‖ₑ) ≠ ∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hP _)]
    exact hSum.tsum_ofReal_lt_top.ne
  have hPSum : IntegrableOn (fun z => ∑' k,P k z) D := by
    have hm (k : ℕ) : Measurable (P k) := by
      have hK := Complex.continuous_re.measurable.comp
        (free_hyperbolic_green_profile_measurable r hr)
      have he (z : ℍ) :
          P k z = (freeHyperbolicGreenProfile (r : ℂ) (dist z (A^(k+1) • z))).re :=
        congrArg Complex.re (cyclic_hyperbolic_green_projection A hγ r (k+1) z)
      rw [funext he]
      exact hK.comp (continuous_id.dist (continuous_const_smul _)).measurable
    refine ⟨(Measurable.tsum hm).aestronglyMeasurable,?_⟩
    apply hasFiniteIntegral_iff_enorm.mpr
    apply lt_of_le_of_lt (lintegral_mono (fun z => enorm_tsum_le_tsum_enorm (f := fun k => P k z)))
    rw [lintegral_tsum (fun k => (hm k).enorm.aemeasurable)]
    exact hENN.lt_top
  have hGSum (z : ℍ) : Summable (G z) := by
    have hinj : Function.Injective (fun n : NonzeroPeriod => γ^(n : ℤ)) :=
      hPow.comp Subtype.val_injective
    have h := (actual_free_green_lift_abs_summable Γ r hr z z).comp_injective hinj
    exact h.of_norm_bounded (fun n => Complex.abs_re_le_norm
      (freeHyperbolicGreenProfile (r : ℂ) (dist z (γ^(n : ℤ) • z))))
  have hF (z : ℍ) : F z = 2 * ∑' k,P k z := by
    change (∑' n,G z n) = _
    rw [← signedPeriod.tsum_eq]
    have he : Summable (fun n => G z (signedPeriod n)) := signedPeriod.summable_iff.mpr (hGSum z)
    rw [Summable.tsum_sum (he.comp_injective Sum.inl_injective)
      (he.comp_injective Sum.inr_injective)]
    simp_rw [hGPositivePeriod,hGNegativePeriod,two_mul]
  have hFfun : F = fun z => 2 * ∑' k,P k z := funext hF
  refine ⟨by rw [hFfun]; exact hPSum.const_mul 2,?_⟩
  rw [hFfun,integral_const_mul,← integral_tsum_of_summable_integral_norm hP hSum]
  simp_rw [hPIntegral]
  rw [Complex.mul_re]
  norm_num
  exact (RCLike.re_tsum ℂ hSumC.of_norm).symm

/-- The real difference on the entire physical cyclic model, at both
original spectral arguments, has the exact signed repetition integral. -/
theorem actual_hyperbolic_cyclic_green_difference_integral
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let A := (γ : SL(2, ℝ))
    let H := Subgroup.zpowers A
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let _ : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
    let _ : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
    let D := OrbitSurface.fundamentalDomain H
    let K (v u : ℝ) := (freeHyperbolicGreenProfile (v : ℂ) u).re
    let F (z : ℍ) := ∑' n : NonzeroPeriod, (K r (dist z (γ^(n : ℤ) • z)) -
      K w (dist z (γ^(n : ℤ) • z)))
    let J (v : ℝ) := 2*∑' k : ℕ,
      ∫ q, cyclicHyperbolicGreenKernel A hγ v (k+1) q ∂OrbitSurface.area H
    IntegrableOn F D ∧ (∫ z in D,F z) = (J r - J w).re := by
  intro A H hH hDisc hFree D K F J
  have hPow := (original_hyperbolic_cyclic_power_data γ hγ hPrim).1
  have hSum (z : ℍ) (v : ℝ) (hv : 1 < v) :
      Summable (fun n : NonzeroPeriod => K v (dist z (γ^(n : ℤ) • z))) := by
    have h := (actual_free_green_lift_abs_summable Γ v hv z z).comp_injective
      (hPow.comp (Subtype.val_injective : Function.Injective (fun n : NonzeroPeriod => (n : ℤ))))
    exact h.of_norm_bounded (fun _ => Complex.abs_re_le_norm _)
  have hF : F = (fun z => (∑' n : NonzeroPeriod, K r (dist z (γ^(n : ℤ) • z))) -
      ∑' n : NonzeroPeriod, K w (dist z (γ^(n : ℤ) • z))) := by
    funext z
    exact (hSum z r hr).tsum_sub (hSum z w hw)
  obtain ⟨hIr,hVr⟩ := actual_complete_hyperbolic_cyclic_green_integral γ hγ hPrim r hr
  obtain ⟨hIw,hVw⟩ := actual_complete_hyperbolic_cyclic_green_integral γ hγ hPrim w hw
  rw [hF]
  refine ⟨hIr.sub hIw,?_⟩
  rw [integral_sub hIr hIw,hVr,hVw]
  rfl

/-- On the original physical marked cylinder, the embedded cutoff
complement is absolutely integrable and unfolds with the exact area. -/
theorem actual_complete_hyperbolic_green_cutout
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (V : Set ℍ)
    (hV : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y)
    (χ : ℍ → ℝ) (hχ : Measurable χ) (hBound : ∀ z, ‖χ z‖ ≤ 1)
    (hOff : ∀ z ∉ V, χ z = 0) (hInv : ∀ h : Subgroup.zpowers γ, ∀ z, χ (h • z) = χ z) :
    let A := (γ : SL(2, ℝ))
    let L := Subgroup.zpowers A
    let hL : L ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let _ : DiscreteTopology L := SubgroupLoops.discrete_of_le L Γ hL
    let _ : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L Γ hL
    let D := OrbitSurface.fundamentalDomain L
    let H := Subgroup.zpowers γ
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (z : ℍ) := ∑' n : NonzeroPeriod, K (dist z (γ^(n : ℤ) • z))
    let R := actualCyclicScalarPeriodization H (fun y => χ y^2 * F y)
    let J (z : ℍ) :=
      (∑' d : Set.range (originalCyclicDeckConjugate γ), K (dist z (d.val • z))) - R z
    (∀ x ∈ V, ∀ z : ℍ, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      R z = χ x^2 * F x) ∧
    (∀ z : ℍ, OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → R z = 0) ∧
    IntegrableOn J (OrbitSurface.fundamentalDomain Γ) ∧
    (∫ z in OrbitSurface.fundamentalDomain Γ,J z) = ∫ x in D, (1 - χ x^2) * F x := by
  intro A L hL hDisc hFree D H K F R J
  obtain ⟨hPow,hCent,hNormal⟩ := original_hyperbolic_cyclic_power_data γ hγ hPrim
  have hF : IntegrableOn F D :=
    (actual_hyperbolic_cyclic_green_difference_integral γ hγ hPrim r w hr hw).1
  have hComp : IntegrableOn (fun z => (1 - χ z^2) * F z) D := by
    refine hF.bdd_mul (c := 1) (measurable_const.sub (hχ.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with z
    have hB : χ z^2 ≤ 1 := by
      have hh := hBound z
      rw [Real.norm_eq_abs,abs_le] at hh
      have hLo : 0 ≤ 1 + χ z := by linarith only [hh.1]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) hLo]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hB)]
    exact sub_le_self _ (sq_nonneg _)
  exact actual_complete_cyclic_green_cutout γ hPow hCent hNormal r w hr hw V hV
    χ hχ hBound hOff hInv D (original_cyclic_model_fundamentalDomain Γ γ) hComp

/-- The entire original short conjugacy contribution has exactly the
difference of normalized original short Euler logarithmic factors. -/
theorem original_hyperbolic_waist_green_difference_integral
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (a : ℝ≥0) (ha : a ≠ 0) (hL : translationLength (γ : SL(2, ℝ)) = (a : ℝ))
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let J (z : ℍ) := ∑' d : Set.range (originalCyclicDeckConjugate γ), K (dist z (d.val • z))
    let W (v : ℝ) := logDeriv (sourceEdgeFactor a) (v : ℂ) / (2*(v : ℂ) - 1)
    IntegrableOn J (OrbitSurface.fundamentalDomain Γ) ∧
    Complex.ofReal (∫ z in OrbitSurface.fundamentalDomain Γ,J z) = W r - W w := by
  intro K J W
  have h := (actual_complete_hyperbolic_green_cutout γ hγ hPrim r w hr hw ∅
    (by simp) (fun _ => 0) measurable_const (by simp) (by simp) (by simp)).2.2
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_mul,tsum_zero,
    actualCyclicScalarPeriodization,sub_zero,one_mul] at h
  have hV := (actual_hyperbolic_cyclic_green_difference_integral γ hγ hPrim r w hr hw).2
  rw [hV] at h
  refine ⟨h.1,?_⟩
  have hRe : (∫ z in OrbitSurface.fundamentalDomain Γ,J z) = (W r - W w).re :=
    h.2.trans (congrArg Complex.re (congrArg₂ (· - ·)
      (actual_waist_green_orbital_mass a ha (γ : SL(2, ℝ)) hγ hL r hr).symm
      (actual_waist_green_orbital_mass a ha (γ : SL(2, ℝ)) hγ hL w hw).symm))
  have hIm (v : ℝ) (hv : 1 < v) : (W v).im = 0 := by
    let A := (γ : SL(2, ℝ))
    let : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hγ
    let : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hγ
    let B (k : ℕ) := ∫ q, cyclicHyperbolicGreenKernel A hγ v (k+1) q
      ∂OrbitSurface.area (Subgroup.zpowers A)
    have hB : Summable B := (integral_positive_cyclic_green_bound A hγ v hv).of_norm
    have hBi (k : ℕ) : (B k).im = 0 := by
      dsimp only [B]
      rw [(actual_hyperbolic_green_orbital_row A hγ v hv (k+1) (by omega)).2,Complex.ofReal_im]
    change (logDeriv (sourceEdgeFactor a) (v : ℂ) / (2*(v : ℂ) - 1)).im = 0
    rw [actual_waist_green_orbital_mass a ha A hγ hL v hv,Complex.mul_im]
    change (2 : ℂ).re * (∑' k,B k).im + (2 : ℂ).im * (∑' k,B k).re = 0
    rw [show (∑' k,B k).im = ∑' k, (B k).im from RCLike.im_tsum ℂ hB]
    simp [hBi]
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using hRe
  · rw [Complex.ofReal_im,Complex.sub_im,hIm r hr,hIm w hw,sub_zero]

end WP.V5.Spectral.SchulzeExact
