import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusRatio

/-! The two marked side series with the endpoint scale kept in their ratio. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseGeometry.EndpointPositive
open Set WP.Analysis WP.TightSeparating WP.V5.Stage1.StableEnvelope

/-- The exponential formula of the exact component pair retains the
un-tilted factor `Z(x) * rho(x)^(r-1/2)`. -/
lemma endpoint_factor_bound (K ε Z R : ℝ) (hK : 1 ≤ K) (hε : 0 < ε)
    (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hz : Z ≤ K * Real.rpow ε (5 / 4 : ℝ))
    (hρ : R ≤ K * Real.sqrt ε) (r : ℕ) (hr : 1 ≤ r) :
    Z * Real.rpow R ((r : ℝ) - 1 / 2) ≤ K * K ^ r * Real.rpow ε (1 + (r : ℝ) / 2) := by
  let q : ℝ := (r : ℝ) - 1 / 2
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hqp : q ≤ r := by dsimp [q]; linarith
  have hkpow : Real.rpow K q ≤ K ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK hqp
  have hpower :
      Real.rpow ε (5 / 4 : ℝ) * Real.rpow (Real.sqrt ε) q =
        Real.rpow ε (1 + (r : ℝ) / 2) := by
    simp only [Real.sqrt_eq_rpow, Real.rpow_eq_pow]
    rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1
    dsimp [q]
    ring
  change Z * Real.rpow R q ≤ _
  calc
    _ ≤ (K * Real.rpow ε (5 / 4 : ℝ)) * Real.rpow (K * Real.sqrt ε) q :=
      mul_le_mul hz (Real.rpow_le_rpow hR hρ hq) (Real.rpow_nonneg hR _)
        (mul_nonneg (by linarith : 0 ≤ K) (Real.rpow_nonneg hε.le _))
    _ = (K * Real.rpow K q) * (Real.rpow ε (5 / 4 : ℝ) *
          Real.rpow (Real.sqrt ε) q) := by
      simp only [Real.rpow_eq_pow]
      rw [Real.mul_rpow (by linarith : 0 ≤ K) (Real.sqrt_nonneg ε)]
      ring
    _ ≤ _ := by
      rw [hpower]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkpow (by linarith)) (Real.rpow_nonneg hε.le _)

lemma marked_pair_le_component (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      ∀ x t : ℝ, x ∈ Ioo (0 : ℝ) xCritical → t ∈ Ioo (0 : ℝ) xCritical →
      markedF P i r t * markedF P j r x / markedF P g 1 x ≤
        A * (componentScale i r (inverseY t) * componentScale j r (inverseY x) /
          componentScale g 1 (inverseY x)) := by
  obtain ⟨C,hC,hupper⟩ := all_positive_marking_component_envelope P
  obtain ⟨c,hc,hlower⟩ := parent_component_lower P
  refine ⟨C ^ 2 / c,by positivity,?_⟩
  intro g i j r hi hj hr he x t hx ht
  have hsi : Stable i r := by unfold Stable; omega
  have hsj : Stable j r := by unfold Stable; omega
  have hsg : Stable g 1 := by unfold Stable; omega
  have hYt := inverseY_branch t ⟨ht.1.le,ht.2⟩
  have hYx := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hI := hupper i r hr hsi _ hYt.1
  have hJ := hupper j r hr hsj _ hYx.1
  have hG := hlower g hsg _ hYx.1
  rw [hYt.2] at hI
  rw [hYx.2] at hJ hG
  have hCI := componentScale_pos i r hsi _ hYt.1
  have hCJ := componentScale_pos j r hsj _ hYx.1
  have hCG := componentScale_pos g 1 hsg _ hYx.1
  have hFJ := markedF_positive_cusp_weight P j r hr hsj x ⟨hx.1.le,hx.2⟩
  calc
    _ ≤ (C * componentScale i r (inverseY t) * (C * componentScale j r (inverseY x))) /
          markedF P g 1 x := div_le_div_of_nonneg_right
      (mul_le_mul hI hJ hFJ.le (mul_pos hC hCI).le) ((mul_pos hc hCG).trans_le hG).le
    _ ≤ (C * componentScale i r (inverseY t) * (C * componentScale j r (inverseY x))) /
          (c * componentScale g 1 (inverseY x)) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_pos hC hCI).le (mul_pos hC hCJ).le)
        (mul_pos hc hCG) hG
    _ = _ := by field_simp

/-- The original marked component ratio decays like epsilon to the power
1+r/2, while the tilt cost depends only on the smaller side complexity. -/
theorem marked_pair_endpoint_bound (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      ∀ x v B K : ℝ, x ∈ Ioo (0 : ℝ) xCritical →
      x * Real.exp v ∈ Ioo (0 : ℝ) xCritical → 0 ≤ v → 0 ≤ B → 1 ≤ K →
      endpointZ x ≤ K * Real.rpow (1 - x / xCritical) (5 / 4 : ℝ) →
      endpointRho x ≤ K * Real.sqrt (1 - x / xCritical) →
      |Real.log (endpointRho (x * Real.exp v)) - Real.log (endpointRho x)| ≤ B * v →
      |Real.log (endpointZ (x * Real.exp v)) - Real.log (endpointZ x)| ≤ B * v →
      Real.exp (v * (complexity i r : ℝ)) *
        (markedF P i r (x * Real.exp v) * markedF P j r x / markedF P g 1 x) ≤
        A * K * (4 * K) ^ r * Real.rpow (1 - x / xCritical) (1 + (r : ℝ) / 2) *
          Real.exp ((1 + 3 / 2 * B) * v * (complexity i r : ℝ)) *
          (gammaWeight (complexity i r) * gammaWeight (complexity j r) / gammaWeight (2*g-1)) := by
  obtain ⟨A,hA,hpair⟩ := marked_pair_le_component P
  refine ⟨A,hA,?_⟩
  intro g i j r hi hj hr he x v B K hx ht hv hB hK hz hρ htiltρ htiltZ
  let H : ℝ := complexity i r
  let q : ℝ := (r : ℝ) - 1 / 2
  let tilt : ℝ := -(H * (Real.log (endpointZ (x * Real.exp v)) - Real.log (endpointZ x))) +
    ((r : ℝ) / 2) * (Real.log (endpointRho (x * Real.exp v)) - Real.log (endpointRho x))
  let Γ : ℝ := gammaWeight (complexity i r) * gammaWeight (complexity j r) / gammaWeight (2*g-1)
  have hY := (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hZ : 0 < endpointZ x := marked_Z_pos _ hY
  have hR : 0 < endpointRho x := r_pos _ hY
  have hε : 0 < 1 - x / xCritical :=
    sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have hΓ : 0 ≤ Γ := div_nonneg
    (mul_nonneg (gammaWeight_pos _ (by unfold complexity; omega)).le
      (gammaWeight_pos _ (by unfold complexity; omega)).le)
    (gammaWeight_pos _ (by omega)).le
  have hri : (r : ℝ) ≤ H := by
    dsimp only [H]
    exact_mod_cast (show r ≤ complexity i r by unfold complexity; omega)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have htilt : v * H + tilt ≤ (1 + 3 / 2 * B) * v * H := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp htiltρ).2
      (show 0 ≤ (r : ℝ) / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp htiltZ).1 hH
    have h3 := mul_le_mul_of_nonneg_right hri (mul_nonneg hB hv)
    dsimp only [tilt]
    linarith only [h1,h2,h3]
  have hfour :
      Real.exp (((r : ℝ) - 1) * Real.log 4) ≤ (4 : ℝ) ^ r := by
    conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hqexp : Real.exp (q * Real.log (endpointRho x)) = Real.rpow (endpointRho x) q := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_def_of_pos hR,mul_comm]
  have hfactor := endpoint_factor_bound K _ _ _ hK hε hZ.le hR.le hz hρ r hr
  calc
    _ ≤ Real.exp (v * H) *
        (A * (componentScale i r (inverseY (x * Real.exp v)) *
          componentScale j r (inverseY x) / componentScale g 1 (inverseY x))) :=
      mul_le_mul_of_nonneg_left (hpair g i j r hi hj hr he x _ hx ht) (Real.exp_pos _).le
    _ = A * (Real.exp (((r : ℝ) - 1) * Real.log 4) *
          (endpointZ x * Real.rpow (endpointRho x) q)) * Real.exp (v * H + tilt) * Γ := by
      rw [PositiveGenus.component_pair_ratio g i j r hi hj hr he x _ hx ht]
      change Real.exp (v * H) * (A * (Real.exp _ * Γ)) = _
      have hex : (((r : ℝ) - 1) * Real.log 4 + Real.log (endpointZ x) +
          q * Real.log (endpointRho x) - H *
            (Real.log (endpointZ (x * Real.exp v)) - Real.log (endpointZ x)) +
          ((r : ℝ) / 2) * (Real.log (endpointRho (x * Real.exp v)) -
            Real.log (endpointRho x))) =
          (((r : ℝ) - 1) * Real.log 4 + Real.log (endpointZ x) +
            q * Real.log (endpointRho x)) + tilt := by dsimp only [tilt]; ring
      have hbase : Real.exp (((r : ℝ) - 1) * Real.log 4 + Real.log (endpointZ x) +
          q * Real.log (endpointRho x)) =
          Real.exp (((r : ℝ) - 1) * Real.log 4) * endpointZ x *
            Real.rpow (endpointRho x) q := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hZ, hqexp]
      rw [hex, Real.exp_add _ tilt, hbase, Real.exp_add (v * H) tilt]
      ring
    _ ≤ A * ((4 : ℝ) ^ r * (K * K ^ r *
          Real.rpow (1 - x / xCritical) (1 + (r : ℝ) / 2))) *
            Real.exp ((1 + 3 / 2 * B) * v * H) * Γ := by
      have hh := mul_le_mul hfour hfactor (mul_nonneg hZ.le (Real.rpow_nonneg hR.le _)) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hh hA.le) (Real.exp_le_exp.mpr htilt)
          (Real.exp_pos _).le (by positivity [Real.rpow_nonneg hε.le (1 + (r : ℝ) / 2)])) hΓ
    _ = _ := by rw [mul_pow]; ring

end WP.V5.DenseGeometry.EndpointPositive
