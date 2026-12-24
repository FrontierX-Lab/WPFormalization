import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalLoopPeriod
import Papers.WP.Proof.Topology.JordanDiskFixedPoint

/-! Distinct velocity preimages from iteration of a simple original based loop. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- A simple original geodesic return generates distinct original velocity
preimages as long as the repeated loop fits inside the given physical disk.
A hypothetical earliest period is a planar Jordan circle and forces a
fixed point of the actual shift in the smaller velocity disk. -/
theorem exists_distinct_iterates_of_original_simple_geodesic
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hShort : Real.sqrt K * (2 * r) < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) {p : M} {v : ℂ} {γ : ℝ → M}
    (hγ : InitialGeodesic w p v γ) (h1 : γ 1 = p) (hγInj : InjOn γ (Ico 0 1))
    {N : ℕ} (hBudget : (N : ℝ) * (Real.sqrt (pointWeight w p) * ‖v‖) < r) :
    ∃ x : ℕ → ℂ, InjOn x (Iic N) ∧
      ∀ i ≤ N, x i ∈ tangentBall w p r ∧ exponential w p (x i) = p := by
  classical
  let μ := Real.sqrt (pointWeight w p)
  let ℓ := μ * ‖v‖
  change (N : ℝ) * ℓ < r at hBudget
  have hμ : 0 < μ := Real.sqrt_pos.mpr (pointWeight_pos w p)
  have hℓ : 0 ≤ ℓ := mul_nonneg hμ.le (norm_nonneg _)
  have hγC : IsC1Curve A γ := ⟨hγ.1.1, fun i ↦ (hγ.1.2 i).1.of_le (by simp)⟩
  have hSpeed (t : ℝ) : curveSpeed w γ t = ℓ := initialGeodesic_curveSpeed_eq w hγ hw t
  have hLen : (∫ t in (0 : ℝ)..1, curveSpeed w γ t) = ℓ := by
    simp only [hSpeed, intervalIntegral.integral_const, sub_zero, one_smul]
  have hShort' : Real.sqrt K * r < Real.pi := (mul_le_mul_of_nonneg_left
    (by linarith only [hr] : r ≤ 2 * r) (Real.sqrt_nonneg K)).trans_lt hShort
  have hB : (N : ℝ) * (∫ t in (0 : ℝ)..1, curveSpeed w γ t) < r := by simpa only [hLen]
  obtain ⟨x, hx0, hx, hStep⟩ := exists_iterates_of_original_loop w hw hComplete hK hr hShort'
    hCurv hγC hγ.2.1 h1 hB
  simp only [hLen] at hx
  have hUD : (tangentBall w p r : Set ℂ) ⊆ tangentBall w p (2 * r) := by
    intro a ha
    apply (mem_tangentBall_iff_physical_norm w p (2 * r) a).mpr
    exact ((mem_tangentBall_iff_physical_norm w p r a).mp ha).trans_le (by linarith)
  have hBall (i : ℕ) (hi : i ≤ N) : x i ∈ tangentBall w p r :=
    (mem_tangentBall_iff_physical_norm w p r (x i)).mpr
      ((hx i hi).2.trans_lt ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hℓ).trans_lt hBudget))
  refine ⟨x, ?_, fun i hi ↦ ⟨hBall i hi, (hx i hi).1⟩⟩
  have hNoPeriod : ¬ ∃ i : ℕ, 0 < i ∧ i ≤ N ∧ x i = x 0 := by
    intro hPeriod
    let k := Nat.find hPeriod
    have hk : 0 < k := (Nat.find_spec hPeriod).1
    have hkN : k ≤ N := (Nat.find_spec hPeriod).2.1
    have hK0 : x k = x 0 := (Nat.find_spec hPeriod).2.2
    have h1N : 1 ≤ N := hk.trans_le hkN
    have hℓr : ℓ < r := by
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast h1N
      have hh := (mul_le_mul_of_nonneg_right hN hℓ).trans_lt hBudget
      simpa only [one_mul] using hh
    have hv : v ≠ 0 := by
      intro hv0
      have hEq := exponential_smul_eq_geodesic w hComplete hγ (1 / 2)
      have hEq' := exponential_smul_eq_geodesic w hComplete hγ 0
      simp only [hv0, smul_zero] at hEq hEq'
      have hTim := hγInj (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
        (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num) (hEq'.symm.trans hEq)
      norm_num at hTim
    have hx1 : x 1 = v := by
      obtain ⟨β, hβ, hβ0, hβ1, hβEq, hβD⟩ := hStep 0 (zero_lt_one.trans_le h1N)
      let b (t : ℝ) : ℂ := t • v
      have hb : ContinuousOn b (Icc 0 1) :=
        (continuous_id.smul continuous_const).continuousOn
      have hbEq : EqOn (exponential w p ∘ b) γ (Icc 0 1) :=
        fun t _ ↦ exponential_smul_eq_geodesic w hComplete hγ t
      have hbD : MapsTo b (Icc 0 1) (tangentBall w p r) := by
        intro t ht
        apply (mem_tangentBall_iff_physical_norm w p r _).mpr
        have hnv : ‖b t‖ ≤ ‖v‖ := by
          rw [show b t = t • v from rfl, norm_smul, Real.norm_of_nonneg ht.1]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
        exact (mul_le_mul_of_nonneg_left hnv hμ.le).trans_lt hℓr
      have hSame := original_lift_eq_of_agree_at w hw hComplete hK hShort' hCurv
        hβ hb hβEq hbEq hβD hbD (show (0 : ℝ) ∈ Icc 0 1 by simp)
        (hβ0.trans (by simpa only [b, zero_smul] using hx0))
      have he := hSame (show (1 : ℝ) ∈ Icc 0 1 by simp)
      simpa only [hβ1, b, one_smul, zero_add] using he
    have hShiftBudget : Real.sqrt (pointWeight w p) * ‖v‖ + r ≤ 2 * r := by
      change ℓ + r ≤ 2 * r
      linarith only [hℓr]
    obtain ⟨T, hT0, hT, hTD, hProj, hFix⟩ := exists_original_exponential_sheet_shift w hw
      hComplete hK (by positivity : 0 < 2 * r) hr hShort hCurv p hv
      (hx1 ▸ (hx 1 h1N).1) hShiftBudget
    have hxInj : InjOn x (Iio k) := by
      intro i hi j hj hij
      have hOrder {a b : ℕ} (ha : a < b) (hb : b < k) (he : x a = x b) : False := by
        have hbN : b ≤ N := hb.le.trans hkN
        obtain ⟨n, hn, hnB, hEq⟩ := original_loop_iteration_return_of_collision
          w hw hComplete hK hShort' hCurv (N := b) (fun i hi ↦ hStep i (hi.trans_le hbN))
          ha le_rfl he
        exact (Nat.find_min hPeriod (hnB.trans_lt hb)) ⟨hn, hnB.trans hbN, hEq⟩
      exact le_antisymm (not_lt.mp (fun h ↦ hOrder h hi hij.symm))
        (not_lt.mp (fun h ↦ hOrder h hj hij))
    obtain ⟨c, hc, hcD, hcT⟩ := exists_jordan_of_original_lifted_period w hw hComplete hK
      hShort hCurv hγInj hk hK0 hxInj (fun i hi ↦ hStep i (hi.trans_le hkN)) hUD
      (by simpa only [hx0, hx1] using hT0) hT.continuousOn hTD hProj
    have hBallEq : (tangentBall w p r : Set ℂ) = ball 0 (r / μ) := by
      ext y
      rw [mem_tangentBall_iff_physical_norm, mem_ball, dist_zero_right, lt_div_iff₀ hμ, mul_comm]
    have hCR (z : Circle) : ‖c z‖ < r / μ := by
      have hh : c z ∈ (tangentBall w p r : Set ℂ) := hcD z
      rwa [hBallEq, mem_ball, dist_zero_right] at hh
    rw [hBallEq] at hT
    obtain ⟨y, hy, hEq⟩ := WP.Topology.PlanarJordan.exists_fixedPoint_of_preserves_jordan_curve
      c hc hCR hT hcT
    have hy' : y ∈ (tangentBall w p r : Set ℂ) := hBallEq.symm ▸ hy
    exact hFix y hy' hEq
  intro i hi j hj hij
  have hContr {a b : ℕ} (hab : a < b) (hb : b ≤ N) (he : x a = x b) : False :=
    hNoPeriod (original_loop_iteration_return_of_collision w hw hComplete hK hShort' hCurv
      hStep hab hb he)
  exact le_antisymm (not_lt.mp (fun h ↦ hContr h hi hij.symm))
    (not_lt.mp (fun h ↦ hContr h hj hij))

end WP.V5.Geometry.ConformalNormal.MetricConstruction
