import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualFullPointHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PolynomialMassWeight
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Polynomial domination on the original point spectrum also handles
compact Abel tests, whose weights are not fixed Gaussian weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

/-- The small and embedded original point measures satisfy one finite
polynomial bound on the same nonnegative energy axis. -/
theorem exists_actual_full_point_mass_polynomial (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hf : OrbitSurface.area Γ univ≠⊤) :
    let ν := PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,ν (Icc 0 ((n:ℝ)+1))≤ENNReal.ofReal (C*((n:ℝ)+1)^12) := by
  intro ν
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hf.lt_top⟩
  obtain ⟨C,hC,hBound⟩ := ActualOperator.exists_actual_embedded_point_mass_polynomial Γ hG
  have hSmall : ν (Ico 0 (1/4)) < ⊤ :=
    (Classical.actual_full_small_point_count Γ hG hf).trans_lt (ENNReal.natCast_lt_top _)
  let a := (ν (Ico 0 (1/4))).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨a+C*2^12,by positivity,?_⟩
  intro n
  let R := (n : ℝ)+1
  have hR₁ : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR : 1/4 ≤ R := (by norm_num : (1/4 : ℝ) ≤ 1).trans hR₁
  have hCover : Icc 0 R ⊆ Ico 0 (1/4) ∪ Icc (1/4) R := by
    intro x hx
    rcases lt_or_ge x (1/4) with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  have hRU : R+1 ≤ 2*R := by linarith only [hR₁]
  have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ R+1) hRU 12
  have hRpow : 1 ≤ R^12 := one_le_pow₀ hR₁
  calc
    _ ≤ ν (Ico 0 (1/4)) + ν (Icc (1/4) R) :=
      (measure_mono hCover).trans (measure_union_le _ _)
    _ ≤ ν (Ico 0 (1/4)) + ENNReal.ofReal (C*(R+1)^12) := add_le_add_right (hBound R hR) _
    _ = ENNReal.ofReal (a+C*(R+1)^12) := by
      rw [ENNReal.ofReal_add ha (by positivity)]
      rw [ENNReal.ofReal_toReal hSmall.ne]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow] at hPow
      have hAB := mul_le_mul_of_nonneg_left hRpow ha
      have hCD := mul_le_mul_of_nonneg_left hPow hC
      change a+C*(R+1)^12 ≤ (a+C*2^12)*R^12
      linarith only [hAB,hCD]


/-- Uniform compact test domination with both the actual complementary
interval and the positive continuous-frequency readout. -/
theorem original_point_compact_multiplier_dominated (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hf : OrbitSurface.area Γ univ≠⊤) (q H : ℕ→ℝ→ℝ)
    (hEq : ∀ m r,q m (1/4+r^2)=H m r)
    (B : ℝ) (hB : 0≤B)
    (hLow : ∀ m x,0≤x → x≤1/4 → ‖q m x‖≤B)
    (hFourier : ∀ m r,‖H m r‖≤B)
    (hDecay : ∀ m r,|r|^28*‖H m r‖≤B) :
    let ν := PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)
    ∃ w : ℝ→ℝ, Integrable w ν ∧ ∀ᵐ x ∂ν, ∀ m,‖q m x‖≤w x := by
  intro ν
  obtain ⟨V,hV,hMass⟩ := exists_actual_full_point_mass_polynomial Γ hG hf
  have hNeg : ν (Iio 0)=0 := SignedIntegrals.actual_point_negative_zero Γ hG
  let A : ℝ := B*3^14
  let w (x : ℝ) := A*(1+max 0 x)^(-(14:ℤ))
  have hw : Integrable w ν := by
    simpa only [w,show (-((12:ℕ):ℤ)-2)=-(14:ℤ) by norm_num] using
      (polynomial_mass_inverse_square_weight ν hNeg V hV 12 hMass).const_mul A
  refine ⟨w,hw,?_⟩
  have hx : ∀ᵐ x ∂ν,x∈Ici (0:ℝ) := by
    rw [ae_iff]
    change ν {x : ℝ | ¬0≤x}=0
    convert hNeg using 2
    ext x
    exact not_le
  filter_upwards [hx] with x hx
  have hx₀ : 0≤x := hx
  intro m
  rw [show w x=A*((1+x)^14)⁻¹ by simp [w,max_eq_right hx₀,zpow_neg]]
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<(1+x)^14)).mpr
  by_cases h : x≤1
  · have hq : ‖q m x‖≤B := by
      by_cases hq : x≤1/4
      · exact hLow m x hx₀ hq
      · let r := Real.sqrt (x-1/4)
        have he : (1/4:ℝ)+r^2=x := by dsimp [r]; rw [Real.sq_sqrt (by linarith)]; ring
        rw [←he,hEq]
        exact hFourier m r
    have hPow : (1+x)^14≤3^14 := pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul hq hPow (by positivity) hB
  · let r := Real.sqrt (x-1/4)
    have hr : r^2=x-1/4 := Real.sq_sqrt (by linarith)
    have hEq' : (1/4:ℝ)+r^2=x := by rw [hr]; ring
    have hxR : 1+x≤3*r^2 := by rw [hr]; linarith
    have hPow : (1+x)^14≤3^14*|r|^28 := by
      apply (pow_le_pow_left₀ (by positivity) hxR 14).trans_eq
      rw [mul_pow,abs_of_nonneg (Real.sqrt_nonneg _),←pow_mul]
    calc
      _ ≤ ‖q m x‖*(3^14*|r|^28) := mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
      _ = 3^14*(|r|^28*‖H m r‖) := by rw [←hEq',hEq]; ring
      _ ≤ A := by
        dsimp only [A]
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hDecay m r) (show 0≤(3:ℝ)^14 by positivity)

/-- The exact point spectral measure admits dominated passage from the
compact spectral multipliers to a real positive-time Gaussian. -/
theorem original_point_compact_multiplier_heat_limit (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hf : OrbitSurface.area Γ univ≠⊤) (q H : ℕ→ℝ→ℝ)
    (hEq : ∀ m r,q m (1/4+r^2)=H m r)
    (B : ℝ) (hB : 0≤B)
    (hLow : ∀ m x,0≤x → x≤1/4 → ‖q m x‖≤B)
    (hFourier : ∀ m r,‖H m r‖≤B)
    (hDecay : ∀ m r,|r|^28*‖H m r‖≤B)
    (hq : ∀ m,Measurable (q m)) (t : ℝ)
    (hLim : ∀ x≥0,Tendsto (fun m => q m x) atTop (𝓝 (Real.exp (-t*x)))) :
    let ν := PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)
    (∀ m,Integrable (q m) ν) ∧
      Tendsto (fun m => ∫ x,q m x ∂ν) atTop (𝓝 (∫ x,Real.exp (-t*x) ∂ν)) := by
  intro ν
  obtain ⟨v,hv,hvM⟩ := original_point_compact_multiplier_dominated Γ hG hf q H hEq B hB hLow hFourier hDecay
  have hx : ∀ᵐ x ∂ν,x∈Ici (0:ℝ) := by
    rw [ae_iff]
    have hNeg := SignedIntegrals.actual_point_negative_zero Γ hG
    change ν {x : ℝ | ¬0≤x}=0
    convert hNeg using 2
    ext x
    exact not_le
  refine ⟨fun m => hv.mono' (hq m).aestronglyMeasurable (hvM.mono fun _ h => h m),?_⟩
  apply tendsto_integral_filter_of_dominated_convergence v
  · exact Eventually.of_forall fun m => (hq m).aestronglyMeasurable
  · exact Eventually.of_forall fun m => hvM.mono fun _ h => h m
  · exact hv
  · exact hx.mono fun x h => hLim x h

end WP.V5.Stage1.RegularizedHeat
