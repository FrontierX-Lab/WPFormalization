import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.AngleMonotonicity

/-! The independent pointwise BC coefficient input yields the actual
absolute scaled limit H. The native endpoint pi is treated by its existing
empty cell, explicitly distinct from BC's separate nil endpoint convention.
No near-pi relative estimate or growing-prefix rate follows merely here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.CompactCoefficient
open Common

theorem native_cellMeasure_pi_zero (s : Shape) : cellMeasure Real.pi s=0 := by
  have he : {x : Coordinates s | Admissible Real.pi s x}=∅ := by
    ext x
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
    intro h
    cases s with
    | nil => exact (lt_irrefl Real.pi) h.2
    | node u l r => cases u; exact (lt_irrefl Real.pi) h.2.1
  rw [cellMeasure,he,Measure.restrict_empty]

theorem native_treeCoefficient_pi_zero (N : ℕ) : treeCoefficient N Real.pi=0 := by
  classical
  simp [treeCoefficient,native_cellMeasure_pi_zero]

theorem scaledTreeCoefficient_pi_zero (N : ℕ) : scaledTreeCoefficient N Real.pi=0 := by
  simp [scaledTreeCoefficient,native_treeCoefficient_pi_zero]

theorem H_pi_zero : H Real.pi=0 := by
  rw [←legacy_H]
  exact WP.V5.BC.criticalH_pi

theorem continuous_H : Continuous H := by
  rw [← show WP.V5.BC.criticalH=H from funext legacy_H]
  exact WP.V5.BC.continuous_criticalH

theorem scaledTreeCoefficient_pointwise (θ : SpineType) :
    Tendsto (fun N : ℕ => scaledTreeCoefficient N θ.val) atTop (𝓝 (H θ.val)) := by
  have hH : H θ.val≠0 := by rw [←legacy_H]; exact (WP.V5.BC.criticalH_pos _ θ.property).ne'
  have hs := tree_coefficient_asymptotic_and_uniform_bound.1 θ.val θ.property
  have hlim := (tendsto_const_nhds (x := H θ.val)).mul hs
  have hlim' : Tendsto (fun N : ℕ => H θ.val *
      (xiCrit^N*(treeCoefficient N θ.val).toReal /
        (H θ.val*coefficientConstant*(N:ℝ)^(-3/2:ℝ)))) atTop (𝓝 (H θ.val)) := by
    simpa only [mul_one] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hp : (N:ℝ)^(-((3:ℝ)/2))≠0 := (Real.rpow_pos_of_pos hNR _).ne'
  unfold scaledTreeCoefficient
  field_simp [hH,coefficientConstant_pos.ne',hp]

theorem scaledTreeCoefficient_pointwise_closed (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) :
    Tendsto (fun N : ℕ => scaledTreeCoefficient N θ) atTop (𝓝 (H θ)) := by
  by_cases he : θ=Real.pi
  · subst θ
    simpa only [scaledTreeCoefficient_pi_zero,H_pi_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · exact scaledTreeCoefficient_pointwise ⟨θ,hθ.1,lt_of_le_of_ne hθ.2 he⟩

end WP.V5.Brownian.BC.CompactCoefficient
