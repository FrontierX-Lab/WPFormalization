import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRingSlope

/-! The signed angular integral reads the determinant with C¹ data. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Annulus

local notation "U" => (Icc (0 : ℝ) 1)
local notation "S" => (ℝ × ℝ)
variable {a b r x : ℝ} {f g : S → ℝ}

def wedge (f g : S → ℝ) (z : S) := dr f z * dt g z - dt f z * dr g z

theorem loop_derivative (hf : onStrip a b f) (hg : onStrip a b g)
    (hp : ∀ u ∈ Icc a b, f (u, 1) = f (u, 0) ∧ g (u, 1) = g (u, 0) - 1)
    (hr : r ∈ Ioo a b) :
    HasDerivAt (loop f g) (∫ t in (0 : ℝ)..1, wedge f g (r, t)) r := by
  have hr' := Ioo_subset_Icc_self hr
  let D (x : ℝ) := ∫ t in (0 : ℝ)..1, divided f g r (x, t)
  have hD : ContinuousOn D (Icc a b) :=
    integral_continuous (F := fun x t => divided f g r (x, t))
      (divided_continuous hf hg hr')
  have hh : Tendsto D (𝓝[≠] r) (𝓝 (D r)) :=
    (hD.continuousAt (Icc_mem_nhds hr.1 hr.2)).tendsto.mono_left nhdsWithin_le_nhds
  have he : D r = ∫ t in (0 : ℝ)..1, wedge f g (r, t) := by
    simp only [D, divided, wedge, chord_self]
  rw [← he, hasDerivAt_iff_tendsto_slope]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] with x hn hx
  rw [slope_def_field, eq_div_iff (sub_ne_zero.mpr (show x ≠ r from hn))]
  exact loop_difference hf hg hp hr' hx

theorem negative_between (hab : a < b)
    (hf : onStrip a b f) (hg : onStrip a b g)
    (hp : ∀ u ∈ Icc a b, f (u, 1) = f (u, 0) ∧ g (u, 1) = g (u, 0) - 1)
    (he : loop f g b < loop f g a) :
    ∃ z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1, wedge f g z < 0 := by
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope (loop f g)
    (fun r => ∫ t in (0 : ℝ)..1, wedge f g (r, t)) hab (loop_continuous hf hg)
    (fun _ h => loop_derivative hf hg hp h)
  have hv : (∫ t in (0 : ℝ)..1, wedge f g (r, t)) < 0 :=
    hr'.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr he) (sub_pos.mpr hab))
  have hw : ContinuousOn (wedge f g) (strip a b) :=
    (hf.radial.mul hg.angular).sub (hf.angular.mul hg.radial)
  by_contra! h
  have hn := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_const (c := (0 : ℝ)) (μ := volume))
    (slice hw (Ioo_subset_Icc_self hr)).intervalIntegrable
    (fun t ht => h (r, t) ⟨hr, ht⟩)
  exact hv.not_ge (by simpa using hn)

end WP.Analysis.PlanarRegularity.Annulus
