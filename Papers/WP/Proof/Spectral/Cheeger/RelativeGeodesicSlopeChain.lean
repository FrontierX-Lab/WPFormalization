import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable

/-! The optimal factor in the chain rule for squared positive and negative
parts, for the intrinsic pointwise metric slope. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter
open scoped NNReal ENNReal _root_.Topology
open WP.Analysis.MetricRelaxation

variable {X : Type*} [MetricSpace X]

private theorem localSlope_le_of_local_ratio (u v : X → ℝ) (x : X)
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hbound : ∀ y : X, y ≠ x → dist y x < δ →
      ENNReal.ofReal (|u y - u x| / dist y x) ≤
        A * ENNReal.ofReal (|v y - v x| / dist y x)) :
    localSlope u x ≤ A * localSlope v x := by
  let : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, zero_lt_one⟩⟩
  unfold localSlope
  rw [ENNReal.mul_iInf (by simp [hA])]
  refine le_iInf fun r => (iInf_le _ ⟨min r.val δ, lt_min r.property hδ⟩).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun y => ?_
  exact (hbound y.val y.property.1
    (y.property.2.trans_le (min_le_right _ _))).trans
    (le_iSup_of_le ⟨y.val, y.property.1, y.property.2.trans_le (min_le_left _ _)⟩ le_rfl)

private theorem localSlope_ne_top_of_lipschitz {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : X) : localSlope f x ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := (K : ℝ≥0∞)) ENNReal.coe_ne_top
  unfold localSlope
  refine (iInf_le _ ⟨1, zero_lt_one⟩).trans (iSup_le fun y => ?_)
  have hle := hf.dist_le_mul y.val x
  rw [Real.dist_eq] at hle
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (dist_pos.mpr y.property.1)).mpr hle)

private theorem lipschitzWith_sub_constant {f : X → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K f) (c : ℝ) : LipschitzWith K (fun y => f y - c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using h.dist_le_mul x y

/-- For a Lipschitz real test, the squared positive part has slope at most
twice its positive part times the slope of the original function. -/
theorem localSlope_posPart_sq_le {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : ℝ) (x : X) :
    localSlope (fun y => max (f y - c) 0 ^ 2) x ≤
      2 * ENNReal.ofReal (max (f x - c) 0) * localSlope f x := by
  let p : X → ℝ := fun y => max (f y - c) 0
  have hp : LipschitzWith 1 (fun t : ℝ => max (t - c) 0) :=
    (lipschitzWith_sub_constant (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) c).max_const 0
  have hpx : 0 ≤ p x := le_max_right _ _
  have hcont : Continuous p := hp.continuous.comp hf.continuous
  have hmain (ε : ℝ) (hε : 0 < ε) :
      localSlope (fun y => p y ^ 2) x ≤
        ENNReal.ofReal (2 * p x + ε) * localSlope f x := by
    obtain ⟨δ, hδ, hn⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x)) ε hε
    refine localSlope_le_of_local_ratio _ _ x hδ _ ENNReal.ofReal_ne_top (fun y _ hy => ?_)
    have hh := hn hy
    rw [Real.dist_eq] at hh
    have hsum : p y + p x ≤ 2 * p x + ε := by linarith [(abs_lt.mp hh).2]
    have habs := hp.dist_le_mul (f y) (f x)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at habs
    change |p y - p x| ≤ |f y - f x| at habs
    have hmul : |p y ^ 2 - p x ^ 2| ≤ (2 * p x + ε) * |f y - f x| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ p y + p x from by
        exact add_nonneg (le_max_right _ _) (le_max_right _ _))]
      exact mul_le_mul hsum habs (abs_nonneg _) (by positivity)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p x + ε), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmul dist_nonneg)
  have hcont' : Continuous (fun ε : ℝ => ENNReal.ofReal (2 * p x + ε)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * p x + ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (2 * p x))) := by
    simpa only [ContinuousWithinAt, add_zero] using
      (hcont'.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Set.Ioi (0 : ℝ))
  have htend := ENNReal.Tendsto.mul_const hlim (Or.inr (localSlope_ne_top_of_lipschitz hf x))
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at htend
  simpa only [p, ENNReal.ofReal_ofNat] using ge_of_tendsto htend
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hmain ε hε)

theorem localSlope_neg (f : X → ℝ) (x : X) :
    localSlope (fun y => -f y) x = localSlope f x := by
  unfold localSlope
  simp only [neg_sub_neg, abs_sub_comm (f x)]

/-- The corresponding squared negative-part chain bound. -/
theorem localSlope_negPart_sq_le {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : ℝ) (x : X) :
    localSlope (fun y => max (c - f y) 0 ^ 2) x ≤
      2 * ENNReal.ofReal (max (c - f x) 0) * localSlope f x := by
  have hneg : LipschitzWith K (fun y => -f y) := hf.neg
  simpa only [neg_sub_neg, localSlope_neg] using localSlope_posPart_sq_le hneg (-c) x

/-- A bounded positive part can be squared while staying globally Lipschitz. -/
theorem lipschitzWith_posPart_sq {f : X → ℝ} {K M : ℝ≥0}
    (hf : LipschitzWith K f) (c : ℝ) (hb : ∀ y, max (f y - c) 0 ≤ M) :
    LipschitzWith (2 * M * K) (fun y => max (f y - c) 0 ^ 2) := by
  let p : X → ℝ := fun y => max (f y - c) 0
  have hp : LipschitzWith K p := (lipschitzWith_sub_constant hf c).max_const 0
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdist := hp.dist_le_mul x y
  rw [Real.dist_eq] at hdist
  change dist (p x ^ 2) (p y ^ 2) ≤ _
  rw [Real.dist_eq, sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ p x + p y from
    add_nonneg (le_max_right _ _) (le_max_right _ _))]
  rw [mul_comm (p x + p y)]
  push_cast
  calc
    |p x - p y| * (p x + p y) ≤ ((K : ℝ) * dist x y) * (2 * M) :=
      mul_le_mul hdist (by linarith [hb x, hb y])
        (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by positivity)
    _ = _ := by ring

end WP.Spectral.RelativeGeodesic
