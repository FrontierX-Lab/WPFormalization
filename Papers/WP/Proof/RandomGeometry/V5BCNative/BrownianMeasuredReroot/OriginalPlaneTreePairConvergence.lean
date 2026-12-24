import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePathLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkAverages

/-! Joint convergence on the two continuous path coordinates from mixed
Fourier tests. Use disjoint time windows and interpolate between the records. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

private abbrev P := C(I, ℝ)

private def leftTime (s : I) : I := ⟨min 1 (3 * s.val),
  le_min zero_le_one (mul_nonneg (by norm_num) s.property.1), min_le_left _ _⟩

private def rightTime (s : I) : I := ⟨max 0 (3 * s.val - 2), le_max_left _ _,
  max_le zero_le_one (by linarith [s.property.2])⟩

private def mix (s : I) : ℝ := min 1 (max 0 (3 * s.val - 1))

private theorem leftTime_continuous : Continuous leftTime := by unfold leftTime; fun_prop
private theorem rightTime_continuous : Continuous rightTime := by unfold rightTime; fun_prop
private theorem mix_continuous : Continuous mix := by unfold mix; fun_prop

private def encode (x : P × P) : P where
  toFun s := (1 - mix s) * x.1 (leftTime s) + mix s * x.2 (rightTime s)
  continuous_toFun := ((continuous_const.sub mix_continuous).mul
    (x.1.continuous.comp leftTime_continuous)).add
    (mix_continuous.mul (x.2.continuous.comp rightTime_continuous))

private theorem continuous_encode : Continuous encode := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_const.sub (mix_continuous.comp continuous_snd)).mul
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (leftTime_continuous.comp continuous_snd)))).add
    ((mix_continuous.comp continuous_snd).mul
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (rightTime_continuous.comp continuous_snd))))

private def firstTime : C(I, I) :=
  ⟨fun s => ⟨s.val / 3, div_nonneg s.property.1 (by norm_num), by linarith [s.property.2]⟩,
    by fun_prop⟩

private def lastTime : C(I, I) :=
  ⟨fun s => ⟨(s.val + 2) / 3, by linarith [s.property.1], by linarith [s.property.2]⟩,
    by fun_prop⟩

private def decode (x : P) : P × P := (x.comp firstTime, x.comp lastTime)

private theorem continuous_decode : Continuous decode := by unfold decode; fun_prop

private theorem decode_encode (x : P × P) : decode (encode x) = x := by
  apply Prod.ext
  · ext s
    have h₁ : mix (firstTime s) = 0 := by
      change min 1 (max 0 (3 * (s.val / 3) - 1)) = 0
      rw [max_eq_left (by linarith [s.property.2]), min_eq_right zero_le_one]
    have h₂ : leftTime (firstTime s) = s := by
      apply Subtype.ext
      change min 1 (3 * (s.val / 3)) = s.val
      rw [show 3 * (s.val / 3) = s.val by ring, min_eq_right s.property.2]
    simp only [decode, ContinuousMap.comp_apply, encode, ContinuousMap.coe_mk, h₁, h₂,
      sub_zero, one_mul, zero_mul, add_zero]
  · ext s
    have h₁ : mix (lastTime s) = 1 := by
      change min 1 (max 0 (3 * ((s.val + 2) / 3) - 1)) = 1
      exact min_eq_left (le_max_of_le_right (by linarith [s.property.1]))
    have h₂ : rightTime (lastTime s) = s := by
      apply Subtype.ext
      change max 0 (3 * ((s.val + 2) / 3) - 2) = s.val
      rw [show 3 * ((s.val + 2) / 3) - 2 = s.val by ring, max_eq_right s.property.1]
    simp only [decode, ContinuousMap.comp_apply, encode, ContinuousMap.coe_mk, h₁, h₂,
      sub_self, one_mul, zero_mul, zero_add]

private theorem read_encode {k : ℕ} (t : Fin k → I) (c : Fin k → ℝ) (x : P × P) :
    linearTest t c (encode x) =
      linearTest (leftTime ∘ t) (fun i => c i * (1 - mix (t i))) x.1 *
      linearTest (rightTime ∘ t) (fun i => c i * mix (t i)) x.2 := by
  unfold linearTest
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by
    simp only [encode, ContinuousMap.coe_mk, Function.comp_apply, mul_add, mul_assoc]

private theorem decode_law (p : ProbabilityMeasure (P × P)) :
    (p.map encode).map decode = p := by
  apply Subtype.ext
  change ((p : Measure (P × P)).map encode).map decode = _
  rw [Measure.map_map continuous_decode.measurable continuous_encode.measurable,
    show decode ∘ encode = id from funext decode_encode, Measure.map_id]
  rfl

theorem tendsto_path_pair (p : ℕ → ProbabilityMeasure (P × P)) (μ : ProbabilityMeasure (P × P))
    (ht : IsTightMeasureSet (range (fun n => (p n : Measure (P × P)))))
    (h : ∀ (k : ℕ) (s t : Fin k → I) (d c : Fin k → ℝ),
      Tendsto (fun n => ∫ x, linearTest s d x.1 * linearTest t c x.2
        ∂(p n : Measure (P × P))) atTop
        (𝓝 (∫ x, linearTest s d x.1 * linearTest t c x.2 ∂(μ : Measure (P × P))))) :
    Tendsto p atTop (𝓝 μ) := by
  have hEnc : Tendsto (fun n => (p n).map encode) atTop (𝓝 (μ.map encode)) := by
    apply OddBridge.tendsto_of_linear_char_general
    · refine (ht.map continuous_encode).subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨_, mem_range_self n, rfl⟩
    intro k t c
    have hRead (q : ProbabilityMeasure (P × P)) :
        (∫ x, linearTest t c x ∂(q.map encode : Measure P)) =
        ∫ x, linearTest (leftTime ∘ t) (fun i => c i * (1 - mix (t i))) x.1 *
          linearTest (rightTime ∘ t) (fun i => c i * mix (t i)) x.2 ∂(q : Measure (P × P)) := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_encode.measurable.aemeasurable
        (continuous_linearTest _ _).aestronglyMeasurable]
      simp_rw [read_encode]
    change Tendsto (fun n => ∫ x, linearTest t c x ∂((p n).map encode : Measure P)) atTop
      (𝓝 (∫ x, linearTest t c x ∂(μ.map encode : Measure P)))
    simp_rw [hRead]
    apply h
  have hDec := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hEnc continuous_decode
  simpa only [decode_law] using hDec

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
