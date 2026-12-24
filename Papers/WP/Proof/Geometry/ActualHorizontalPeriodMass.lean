import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Floor.Ring

/-! Unfold a family of intervals on the horizontal unit cusp.
A representative is selected by its marked real endpoint. Endpoints
themselves need not belong to the corresponding intervals. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps
open Set MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Countable ι]

omit [Countable ι] in
private theorem orbit_period_sum (D : ι → Set ℝ) (hD : ∀ i, MeasurableSet (D i))
    (e : ℤ → Equiv.Perm ι) (he : ∀ n i x, x + (n : ℝ) ∈ D (e n i) ↔ x ∈ D i)
    (i : ι) :
    volume (D i) = ∑' n : ℤ, volume (D (e n i) ∩ Ico 0 1) := by
  let B (n : ℤ) := D i ∩ {x : ℝ | x + n ∈ Ico (0 : ℝ) 1}
  have hm (n : ℤ) : MeasurableSet (B n) :=
    (hD i).inter (measurableSet_Ico.preimage (measurable_id.add measurable_const))
  have hb (n : ℤ) (x : ℝ) : x ∈ B n ↔ x ∈ D i ∧ n = -⌊x⌋ := by
    change x ∈ D i ∧ x + n ∈ Ico (0 : ℝ) 1 ↔ _
    rw [← Int.floor_eq_zero_iff, Int.floor_add_intCast]
    exact and_congr_right fun _ => by omega
  have hd : Pairwise (fun n m : ℤ => Disjoint (B n) (B m)) := by
    intro n m h
    exact disjoint_left.mpr fun x hn hm =>
      h (((hb n x).mp hn).2.trans ((hb m x).mp hm).2.symm)
  have hu : D i = ⋃ n, B n := by
    ext x
    simp only [mem_iUnion, hb, exists_eq_right]
  have hvol (n : ℤ) : volume (B n) = volume (D (e n i) ∩ Ico 0 1) := by
    have hset : B n = (fun x : ℝ => x + n) ⁻¹' (D (e n i) ∩ Ico 0 1) := by
      ext x
      simp only [B, mem_inter_iff, mem_ofPred_eq, mem_preimage, he]
    rw [hset, measure_preimage_add_right]
  rw [hu, measure_iUnion hd hm]
  exact tsum_congr hvol

/-- The exact unit mass of one copy of each interval orbit. The
observable is its whole width, even when it crosses the period seam. -/
theorem translated_interval_mass (D : ι → Set ℝ) (hD : ∀ i, MeasurableSet (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hu : ∀ᵐ x : ℝ ∂volume, ∃ i, x ∈ D i)
    (e : ℤ → Equiv.Perm ι) (he : ∀ n i x, x + (n : ℝ) ∈ D (e n i) ↔ x ∈ D i)
    (p : ι → ℝ) (hp : ∀ n i, p (e n i) = p i + (n : ℝ)) :
    (∑' i : ι, if p i ∈ Ico (0 : ℝ) 1 then volume (D i) else 0) = 1 := by
  classical
  let U := Ico (0 : ℝ) 1
  let W (i : ι) := volume (D i ∩ U)
  let F (n : ℤ) (i : ι) := if p i ∈ U then W (e n i) else 0
  let G (n : ℤ) (i : ι) := if p i - n ∈ U then W i else 0
  have hF (i : ι) : (if p i ∈ U then volume (D i) else 0) = ∑' n, F n i := by
    by_cases h : p i ∈ U
    · simp only [F, ite_eq_left h]
      exact orbit_period_sum D hD e he i
    · simp [F, h]
  have hG (i : ι) : (∑' n, G n i) = W i := by
    have hiff (n : ℤ) : p i - n ∈ U ↔ n = ⌊p i⌋ := by
      rw [show U = Ico (0 : ℝ) 1 from rfl, ← Int.floor_eq_zero_iff, Int.floor_sub_intCast]
      omega
    rw [tsum_eq_single ⌊p i⌋]
    · exact ite_eq_left ((hiff _).mpr rfl)
    · exact fun n h => ite_eq_right (mt (hiff n).mp h)
  have hfg (n : ℤ) : (∑' i, F n i) = ∑' i, G n i := by
    rw [← (e n).tsum_eq (G n)]
    exact tsum_congr fun i => by simp only [F, G, hp, add_sub_cancel_right]
  have hpart : (⋃ i, D i ∩ U) =ᵐ[volume] U := by
    filter_upwards [hu] with x hx
    exact propext ⟨fun h => by obtain ⟨_, _, hv⟩ := mem_iUnion.mp h; exact hv,
      fun h => by obtain ⟨i, hi⟩ := hx; exact mem_iUnion.mpr ⟨i, hi, h⟩⟩
  have hdisj : Pairwise fun i j => Disjoint (D i ∩ U) (D j ∩ U) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  calc
    _ = ∑' i, ∑' n, F n i := tsum_congr hF
    _ = ∑' n, ∑' i, F n i := ENNReal.tsum_comm
    _ = ∑' n, ∑' i, G n i := tsum_congr hfg
    _ = ∑' i, ∑' n, G n i := ENNReal.tsum_comm
    _ = ∑' i, W i := tsum_congr hG
    _ = volume (⋃ i, D i ∩ U) :=
      (measure_iUnion hdisj (fun i => (hD i).inter measurableSet_Ico)).symm
    _ = 1 := by rw [measure_congr hpart]; simp [U]

end WP.Geometry.HyperbolicGaps
