import Papers.WP.Proof.Spectral.ActualSignedIntegrals.HeatL1
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The compact energy tests of (19.11) admit uniform heat-weighted
approximation by finite combinations of positive-time exponentials. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal Polynomial

/-- Uniform approximation on the actual nonnegative energy axis, with a
fixed exponential weight. No cutoff or upper bound on the energy appears in
the error estimate. -/
theorem compact_energy_heat_weighted_polynomial
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) (t ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ E : ℝ≥0,
      |F E - Real.exp (-t*(E:ℝ)) * p.eval (Real.exp (-(E:ℝ)))| ≤ ε * Real.exp (-t*(E:ℝ)) := by
  obtain ⟨A,hA⟩ := (show IsCompact (tsupport (F : ℝ≥0 → ℝ)) from F.hasCompactSupport).bddAbove
  have hFzero (E : ℝ≥0) (hE : A < E) : F E = 0 := by
    by_contra he
    exact hE.not_ge (hA (subset_tsupport _ he))
  let f (x : ℝ) : ℝ := if 0 < x then
    F (Real.toNNReal (-Real.log x)) / Real.exp (-t*(-Real.log x)) else 0
  have hnear (x : ℝ) (hx : x < Real.exp (-((A:ℝ)+1))) : f x = 0 := by
    by_cases hpos : 0 < x
    · have hl : Real.log x < -((A:ℝ)+1) := by
        have hh := Real.strictMonoOn_log (show x ∈ Ioi (0:ℝ) from hpos)
          (show Real.exp (-((A:ℝ)+1)) ∈ Ioi (0:ℝ) from Real.exp_pos _) hx
        rwa [Real.log_exp] at hh
      have hl' : 0 ≤ -Real.log x := by linarith [A.property]
      have hE : A < Real.toNNReal (-Real.log x) := by
        change (A:ℝ) < (Real.toNNReal (-Real.log x):ℝ)
        rw [Real.coe_toNNReal _ hl']
        linarith
      simp only [f,ite_eq_left hpos,hFzero _ hE,zero_div]
    · exact ite_eq_right hpos
  have hc : ContinuousOn f (Icc 0 1) := by
    intro x hx
    by_cases hz : x = 0
    · subst x
      apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (x:= (0:ℝ)) (y:= (0:ℝ))).congr
      filter_upwards [Iio_mem_nhds (Real.exp_pos (-((A:ℝ)+1)))] with y hy
      exact (hnear y hy).symm
    · have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hz)
      apply ContinuousAt.continuousWithinAt
      have hl := Real.continuousAt_log hp.ne'
      have hnum := F.continuous.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hl.neg)
      have hden : ContinuousAt (fun y => Real.exp (-t*(-Real.log y))) x :=
        Real.continuous_exp.continuousAt.comp ((continuousAt_const (y:=-t)).mul hl.neg)
      have hh : ContinuousAt (fun y => F (Real.toNNReal (-Real.log y)) /
          Real.exp (-t*(-Real.log y))) x := hnum.div hden (Real.exp_ne_zero _)
      apply hh.congr
      filter_upwards [Ioi_mem_nhds hp] with y hy
      exact (ite_eq_left hy).symm
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc ε hε
  refine ⟨p,?_⟩
  intro E
  have hE : Real.exp (-(E:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr E.property)⟩
  have h := hp _ hE
  have hvalue : f (Real.exp (-(E:ℝ))) = F E / Real.exp (-t*(E:ℝ)) := by
    simp only [f,ite_eq_left (Real.exp_pos _),Real.log_exp,neg_neg,Real.toNNReal_coe]
  rw [hvalue] at h
  let w := Real.exp (-t*(E:ℝ))
  have hw : 0 < w := Real.exp_pos _
  have he : F E-w*p.eval (Real.exp (-(E:ℝ))) =
      w*(F E/w-p.eval (Real.exp (-(E:ℝ)))) := by field_simp
  rw [he,abs_mul,abs_of_pos hw,mul_comm ε]
  rw [abs_sub_comm] at h
  exact mul_le_mul_of_nonneg_left h.le hw.le

end WP.V5.Stage1.RegularizedHeat
