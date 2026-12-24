import Papers.WP.Proof.Geometry.CompactRadialMeasurability.RandomNull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual deterministic common good radii, chosen before sampling and
simultaneously avoiding every original positive scale factor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

theorem exists_small_good_scaled_radius {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → CompactPointedMeasured)
    (hX : AEMeasurable (fun ω => toCompactGHP (X ω)) P)
    (q : ℕ → ℝ≥0) (hq : ∀ i, 0 < q i) (b : ℝ≥0) (hb : 0 < b) :
    ∃ a : ℝ≥0, 0 < a ∧ a < b ∧
      ∀ i, ∀ᵐ ω ∂P, NullRadialBoundary (X ω).toPointedMeasured (a * q i) := by
  have hbase := (ae_restrict_iff' measurableSet_Ioi).mp
    (random_compact_null_radial_boundaries_proved P X hX)
  have hscale (i : ℕ) : ∀ᵐ r : ℝ ∂volume,
      0 < r → ∀ᵐ ω ∂P, NullRadialBoundary (X ω).toPointedMeasured (r.toNNReal * q i) := by
    have hqi : (0 : ℝ) < q i := by exact_mod_cast hq i
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hqi.ne').ae hbase
    filter_upwards [h] with r hr hpos
    have hprod : 0 < (q i : ℝ) * r := mul_pos hqi hpos
    have he : ((q i : ℝ) * r).toNNReal = r.toNNReal * q i := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ hprod.le, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
      exact mul_comm _ _
    simpa only [smul_eq_mul, he] using hr hprod
  have hall : ∀ᵐ r : ℝ ∂volume, ∀ i, 0 < r → ∀ᵐ ω ∂P,
      NullRadialBoundary (X ω).toPointedMeasured (r.toNNReal * q i) :=
    (ae_all_iff).mpr hscale
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : (volume : Measure ℝ) (Ioo 0 (b : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hbR).ne'
  obtain ⟨r,hr,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs (ae_restrict_of_ae hall)
  refine ⟨r.toNNReal, Real.toNNReal_pos.mpr hr.1, ?_, fun i => hgood i hr.1⟩
  change (r.toNNReal : ℝ) < b
  simpa only [Real.coe_toNNReal _ hr.1.le] using hr.2

/-- Entire original target, including deterministic common radii, positivity,
strict decrease and convergence to zero, with all scale factors retained. -/
theorem random_compact_good_scaled_radii_proved {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → CompactPointedMeasured)
    (hX : AEMeasurable (fun ω => toCompactGHP (X ω)) P)
    (q : ℕ → ℝ≥0) (hq : ∀ i, 0 < q i) :
    ∃ a : ℕ → ℝ≥0, (∀ n, 0 < a n) ∧ StrictAnti a ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ n i, ∀ᵐ ω ∂P,
        NullRadialBoundary (X ω).toPointedMeasured (a n * q i) := by
  let G : Set ℝ≥0 := {a | 0 < a ∧ ∀ i, ∀ᵐ ω ∂P,
    NullRadialBoundary (X ω).toPointedMeasured (a * q i)}
  have hex (b : ℝ≥0) (hb : 0 < b) : ∃ a : G, a.val < b := by
    obtain ⟨a,ha,hab,hgood⟩ := exists_small_good_scaled_radius P X hX q hq b hb
    exact ⟨⟨a,ha,hgood⟩,hab⟩
  let pick (b : ℝ≥0) (hb : 0 < b) : G := Classical.choose (hex b hb)
  have hp (b : ℝ≥0) (hb : 0 < b) : (pick b hb).val < b := Classical.choose_spec (hex b hb)
  let step (n : ℕ) (g : G) : G :=
    pick (min g.val (1 / ((n : ℝ≥0) + 2)))
      (lt_min g.property.1 (by positivity))
  let seq : ℕ → G := fun n => Nat.rec (pick 1 zero_lt_one) step n
  have hs (n : ℕ) : (seq (n+1)).val < min (seq n).val (1 / ((n : ℝ≥0) + 2)) :=
    hp _ (lt_min (seq n).property.1 (by positivity))
  have hanti : StrictAnti (fun n => (seq n).val) :=
    strictAnti_nat_of_succ_lt (fun n => (hs n).trans_le (min_le_left _ _))
  have hbound (n : ℕ) : (seq (n+1)).val ≤ 1 / ((n : ℝ≥0) + 2) :=
    (hs n).le.trans (min_le_right _ _)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
    funext n
    congr 1
    push_cast
    ring
  have hr : Tendsto (fun n => ((seq (n+1)).val : ℝ)) atTop (𝓝 0) := by
    have hbR (n : ℕ) : ((seq (n+1)).val : ℝ) ≤ 1 / ((n : ℝ) + 2) := by
      exact_mod_cast hbound n
    exact squeeze_zero (fun n => (seq (n+1)).val.property) hbR hlim
  have ht : Tendsto (fun n => (seq (n+1)).val) atTop (𝓝 0) := NNReal.tendsto_coe.mp hr
  refine ⟨fun n => (seq (n+1)).val, fun n => (seq (n+1)).property.1, ?_, ht,
    fun n i => (seq (n+1)).property.2 i⟩
  exact hanti.comp_strictMono (show StrictMono (fun n : ℕ => n+1) from
    fun _ _ h => Nat.add_lt_add_right h 1)

end WP.V5.MeasuredGeometry.RadialClass
