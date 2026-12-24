import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Compactness.Lindelof

/-! The part of scalar planar Sard where both derivatives vanish. -/

noncomputable section
open Set Filter Metric MeasureTheory Topology
open scoped ContDiff ENNReal NNReal MeasureTheory Function
set_option autoImplicit false

namespace WP.External.Classical

private theorem quadratic_holder_on_critical_slice
    (g : (ℝ × ℝ) → ℝ) (B S : Set (ℝ × ℝ)) (hB : Convex ℝ B)
    (hGS : ∀ x ∈ S, fderiv ℝ g x = 0) (hSB : S ⊆ B)
    (hD : ∀ x ∈ B, DifferentiableAt ℝ g x)
    (hDD : ∀ x ∈ B, DifferentiableAt ℝ (fderiv ℝ g) x)
    (ε : ℝ≥0) (hε : ∀ x ∈ B, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε) :
    HolderOnWith ε 2 g S := by
  intro x hx y hy
  have hxy : ‖g y - g x‖ ≤ (ε : ℝ) * ‖y - x‖ ^ 2 := by
    let R := ‖y - x‖
    have hxR : x ∈ closedBall x R := by simp [R]
    have hyR : y ∈ closedBall x R := by simp [R, dist_eq_norm]
    have hG (z : ℝ × ℝ) (hz : z ∈ B ∩ closedBall x R) :
        ‖fderiv ℝ g z‖ ≤ (ε : ℝ) * R := by
      have hg := Convex.norm_image_sub_le_of_norm_fderiv_le hDD hε hB (hSB hx) hz.1
      rw [hGS x hx, sub_zero] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz.2) ε.coe_nonneg)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hD z hz.1) hG (hB.inter (convex_closedBall x R))
      ⟨hSB hx,hxR⟩ ⟨hSB hy,hyR⟩
    simpa [R,pow_two,mul_assoc] using h
  rw [edist_nndist, edist_nndist, show ((2 : ℝ≥0) : ℝ) = (2 : ℝ) by norm_num,
    ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact_mod_cast (show dist (g x) (g y) ≤ (ε : ℝ) * dist x y ^ 2 by
    rw [dist_comm (g x),dist_comm x,dist_eq_norm,dist_eq_norm]
    exact hxy)

private theorem bounded_flat_critical_image_le
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (g : (ℝ × ℝ) → ℝ)
    (hg : ContDiffOn ℝ 2 g U) (S : Set (ℝ × ℝ))
    (hS : ∀ x ∈ S, x ∈ U ∧ fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0)
    (R : ℝ) (hSR : S ⊆ closedBall 0 R) (ε : ℝ≥0) (hε : 0 < ε) :
    volume (g '' S) ≤ (ε : ℝ≥0∞) * volume (closedBall (0 : ℝ × ℝ) R) := by
  classical
  by_cases hSE : S.Nonempty
  · let : Nonempty S := hSE.to_subtype
    have hD (x : ℝ × ℝ) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
      (hg.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    have hG : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
    have hDD (x : ℝ × ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hG.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    have hBalls (x : S) : ∃ r : ℝ, 0 < r ∧ ball x.val r ⊆ U ∧
        ∀ y ∈ ball x.val r, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ ε := by
      have hx := hS x.val x.property
      have hh := (hG.continuousOn_fderiv_of_isOpen hU (by simp) x.val hx.1).continuousAt
        (hU.mem_nhds hx.1)
      have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
      have hSmall : {y : ℝ × ℝ | ‖fderiv ℝ (fderiv ℝ g) y‖ < ε} ∈ 𝓝 x.val :=
        hh.norm (Iio_mem_nhds (by simpa [hx.2.2] using hε'))
      obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx.1) hSmall)
      exact ⟨r,hr,hB.trans inter_subset_left,fun y hy => le_of_lt (hB hy).2⟩
    choose r hr hBU hBε using hBalls
    obtain ⟨a,ha⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
      (fun x : S => ball x.val (r x)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
    let W (n : ℕ) := ball (a n).val (r (a n)) ∩ closedBall (0 : ℝ × ℝ) R
    let P := disjointed W
    have hP (n : ℕ) : P n ⊆ W n := disjointed_subset W n
    have hPI : S ⊆ ⋃ n, P n := by
      change S ⊆ ⋃ n, disjointed W n
      rw [iUnion_disjointed]
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ha hx)
      exact mem_iUnion.mpr ⟨i,hi,hSR hx⟩
    have hUnion : S = ⋃ n, S ∩ P n := by
      rw [← inter_iUnion, inter_eq_left.mpr hPI]
    have hLocal (n : ℕ) : volume (g '' (S ∩ P n)) ≤ (ε : ℝ≥0∞) * volume (P n) := by
      let B := ball (a n).val (r (a n))
      have hHold := quadratic_holder_on_critical_slice g B (S ∩ P n) (convex_ball _ _)
        (fun x hx => (hS x hx.1).2.1) (fun _ hx => (hP n hx.2).1)
        (fun x hx => hD x (hBU (a n) hx)) (fun x hx => hDD x (hBU (a n) hx)) ε (hBε (a n))
      have h := hHold.hausdorffMeasure_image_le (by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      simp only [hausdorffMeasure_real, ENNReal.rpow_one, NNReal.coe_ofNat, mul_one,
        hausdorffMeasure_prod_real] at h
      exact h.trans (mul_le_mul' le_rfl (measure_mono inter_subset_right))
    calc
      volume (g '' S) ≤ ∑' n, volume (g '' (S ∩ P n)) := by
        nth_rw 1 [hUnion]
        rw [image_iUnion]
        exact measure_iUnion_le _
      _ ≤ ∑' n, (ε : ℝ≥0∞) * volume (P n) := ENNReal.tsum_le_tsum hLocal
      _ = (ε : ℝ≥0∞) * volume (⋃ n, P n) := by
        rw [ENNReal.tsum_mul_left,measure_iUnion (disjoint_disjointed W)
          (MeasurableSet.disjointed fun _ => isOpen_ball.measurableSet.inter measurableSet_closedBall)]
      _ ≤ (ε : ℝ≥0∞) * volume (closedBall (0 : ℝ × ℝ) R) :=
        mul_le_mul' le_rfl (measure_mono (iUnion_subset fun n => (hP n).trans inter_subset_right))
  · simp [Set.not_nonempty_iff_eq_empty.mp hSE]

/-- A twice continuously differentiable scalar function on the plane
maps the locus where both derivatives vanish to a Lebesgue null set. -/
theorem scalar_plane_flat_critical_values_null
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (g : (ℝ × ℝ) → ℝ) (hg : ContDiffOn ℝ 2 g U) :
    volume (g '' {x ∈ U | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0}) = 0 := by
  let S := {x ∈ U | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0}
  have hBound (R : ℝ) : volume (g '' (S ∩ closedBall 0 R)) = 0 := by
    have hT : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * volume (closedBall (0 : ℝ × ℝ) R))
        (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * volume (closedBall (0 : ℝ × ℝ) R))
          (𝓝 0) (𝓝 (((0 : ℝ≥0) : ℝ≥0∞) * volume (closedBall (0 : ℝ × ℝ) R))) :=
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 tendsto_id)
          (Or.inr measure_closedBall_lt_top.ne)
      simp only [zero_mul, ENNReal.coe_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    rw [← nonpos_iff_eq_zero]
    apply ge_of_tendsto hT
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact bounded_flat_critical_image_le U hU g hg _ (fun _ hx => hx.1) R inter_subset_right ε hε
  change volume (g '' S) = 0
  rw [← nonpos_iff_eq_zero, ← iUnion_inter_closedBall_nat S 0, image_iUnion]
  exact (measure_iUnion_le _).trans (by simp [hBound])

end WP.External.Classical
