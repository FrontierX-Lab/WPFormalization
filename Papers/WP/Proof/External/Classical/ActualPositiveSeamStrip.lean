import Papers.WP.Proof.Local.GenuineCutModuli.ActualOneHoledCoordinateIntegral

/-! A normalized half-open strip in the physical seam and twist plane.
The extra finite symmetry is counted before integrating over the twist. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut
open MeasureTheory Set
open scoped ENNReal

/-- One period of the twist at the indicated physical seam length. -/
def seamStripWeight (m : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 ≤ p.2 ∧ p.2 < p.1 then (m : ℝ≥0∞)⁻¹ else 0

theorem measurable_seamStripWeight (m : ℕ) : Measurable (seamStripWeight m) :=
  Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)) measurable_const measurable_const

private theorem sum_strip (m : ℕ) (l t : ℝ) (hl : 0 < l) :
    (∑' n : ℤ, seamStripWeight m (l, t + n * l)) = (m : ℝ≥0∞)⁻¹ := by
  have he (k : ℤ) : (0 ≤ t + k * l ∧ t + k * l < l) ↔ ⌊t / l⌋ = -k := by
    rw [Int.floor_eq_iff, Int.cast_neg, le_div_iff₀ hl, div_lt_iff₀ hl]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [tsum_eq_single (-⌊t / l⌋)]
  · exact ite_eq_left ((he _).mpr (neg_neg _).symm)
  · intro k hk
    exact ite_eq_right (fun h => hk (by rw [(he _).mp h, neg_neg]))

/-- A finite collection of shifted twist lattices yields the required
pointwise partition, with no choice of origin in the twist direction. -/
theorem seamStripWeight_sum {J : Type*} {m : ℕ} (hm : 0 < m)
    (e : Fin m × ℤ ≃ J) (q : J → ℝ × ℝ) (l : ℝ) (hl : 0 < l)
    (t : Fin m → ℝ) (hq : ∀ i n, q (e (i, n)) = (l, t i + n * l)) :
    ∑' j, seamStripWeight m (q j) = 1 := by
  rw [← e.tsum_eq (fun j => seamStripWeight m (q j)), ENNReal.tsum_prod']
  simp_rw [hq, fun i => sum_strip m l (t i) hl]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (by finiteness)]

/-- The original marked plane measure on positive lengths and real twists. -/
def positiveSeamPlane : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

theorem lintegral_seamStripWeight (m : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p.1 * seamStripWeight m p ∂positiveSeamPlane) =
      ∫⁻ l in Ioi (0 : ℝ), f l * (m : ℝ≥0∞)⁻¹ * ENNReal.ofReal l := by
  rw [positiveSeamPlane, lintegral_prod (fun p : ℝ × ℝ => f p.1 * seamStripWeight m p)
    ((hf.comp measurable_fst).mul (measurable_seamStripWeight m)).aemeasurable]
  refine lintegral_congr fun l => ?_
  have h : (fun t : ℝ => f l * seamStripWeight m (l, t)) =
      (Ico 0 l).indicator (fun _ => f l * (m : ℝ≥0∞)⁻¹) := by
    funext t
    simp [seamStripWeight, Set.indicator, Set.mem_Ico]
  rw [h, lintegral_indicator measurableSet_Ico, setLIntegral_const,
    Real.volume_Ico, sub_zero]

end WP.V5.GenuineChildCut
