import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleError

/-! Variable widths permit unbounded curvature on the transition bands. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


open Set MeasureTheory
variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {ν : Measure X}

def varied (a : κ → ℝ) (μ : κ → X → ℝ) (δ : X → κ → ℝ)
    (w : X → ℝ) (Ω : X → Alt d 2) (A : X → κ → Alt d 2) (x : X) :=
  mask a (δ x) μ x * (w x * liouville (Ω x + ∑ i, correction (a i) (δ x i) (μ i x) • A x i))

omit [MeasurableSpace X] in
theorem varied_limit (a : κ → ℝ) (μ : κ → X → ℝ) (δ : ℕ → X → κ → ℝ)
    (w : X → ℝ) (Ω : X → Alt d 2) (A : X → κ → Alt d 2) (x : X)
    (hd : ∀ i, Tendsto (fun n => δ n x i) atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => varied a μ (δ n) w Ω A x) atTop
      (𝓝 ((retained a μ).indicator (fun y => w y * liouville (Ω y)) x)) := by
  apply tendsto_nhds_of_eventually_eq
  by_cases hx : x ∈ retained a μ
  · have hp : ∀ᶠ n in atTop, ∀ i, 0 < δ n x i :=
      eventually_all.mpr fun i => (hd i).eventually self_mem_nhdsWithin
    filter_upwards [hp] with n hn
    have he (i) := correction_zero (hn i) (hx i)
    rw [indicator_of_mem hx, varied, mask,
      Finset.prod_eq_one (fun i _ => (he i).2), one_mul,
      Finset.sum_eq_zero (fun i _ => by rw [(he i).1, zero_smul]), add_zero]
  obtain ⟨i, hi⟩ := not_forall.mp hx
  have h : 0 < a i - μ i x := sub_pos.mpr (not_le.mp hi)
  filter_upwards [(hd i).eventually self_mem_nhdsWithin,
    ((hd i).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h)] with n hn hn'
  have h' : μ i x + δ n x i < a i := by linarith [show δ n x i < _ from hn']
  rw [indicator_of_notMem hx, varied, mask,
    Finset.prod_eq_zero (Finset.mem_univ i)
      (correction_exact (show 0 < δ n x i from hn) h').2, zero_mul]

omit [MeasurableSpace X] in
theorem variety_bound (a : κ → ℝ) (μ : κ → X → ℝ) (δ : X → κ → ℝ)
    (A : X → κ → Alt d 2) (x : X) (hp : ∀ i, 0 < δ x i)
    (hs : ∀ i, δ x i ≤ a i / 2) {B : κ → ℝ} (hb : ∀ i, 0 ≤ B i)
    (ha : ∀ i, μ i x ∈ Ico (a i / 2) (a i) → δ x i * ‖A x i‖ ≤ B i)
    (hm : mask a (δ x) μ x ≠ 0) :
    ‖∑ i, correction (a i) (δ x i) (μ i x) • A x i‖ ≤ ∑ i, B i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hn := (Finset.prod_ne_zero_iff.mp hm) i (Finset.mem_univ _)
  rcases le_or_gt (a i) (μ i x) with h | h
  · rw [(correction_zero (hp i) h).1, zero_smul, norm_zero]
    exact hb i
  have hl : a i / 2 ≤ μ i x := le_of_not_gt fun h' => hn
    (correction_exact (hp i) (by linarith [hs i] : μ i x + δ x i < a i)).2
  have he := correction_bound (hp i) hn
  rw [norm_smul, Real.norm_of_nonneg he.1]
  exact (mul_le_mul_of_nonneg_right he.2 (norm_nonneg _)).trans (ha i ⟨hl, h⟩)

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
