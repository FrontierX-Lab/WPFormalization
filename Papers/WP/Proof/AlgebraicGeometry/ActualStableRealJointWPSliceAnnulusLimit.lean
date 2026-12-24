import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellScale

/-! Convergence of the two square integrals with a vanishing excision error. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville.Puncture

theorem annulus_square_limit {h g : ℂ → ℝ} (hh : Integrable h) (hg : Integrable g)
    {e : ℕ → ℂ → ℝ} (hi : ∀ᶠ n in atTop, Integrable (e n))
    (ht : Tendsto (fun n => ∫ z, e n z) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ z, annulus (n + 1) z * (h z - g z) + e n z)
      atTop (𝓝 ((∫ z, h z) - ∫ z, g z)) := by
  let f := h - g
  have hf : Integrable f := hh.sub hg
  let F (n : ℕ) (z : ℂ) := annulus (n + 1) z * f z
  have hb (n : ℕ) (z : ℂ) : ‖annulus (n + 1) z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (annulus_range _ _).1]
    exact (annulus_range _ _).2
  have hF (n : ℕ) : Integrable (F n) :=
    hf.bdd_mul (annulus_smooth (a := (n : ℝ) + 1) (by positivity)).continuous.aestronglyMeasurable
      (Eventually.of_forall (hb n))
  have hl : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z, f z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (hF n).aestronglyMeasurable) hf.norm ?_ ?_
    · intro n
      filter_upwards with z
      unfold F
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n z)
    have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (0 : ℂ))
    filter_upwards [hn] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [annulus_eventually hz] with n hn
    exact ((congrArg (· * f z) (show annulus (n + 1) z = 1 from hn.self_of_nhds)).trans
      (one_mul _)).symm
  have he := hl.add ht
  rw [add_zero, show (∫ z, f z) = _ from integral_sub hh hg] at he
  apply he.congr'
  filter_upwards [hi] with n hi'
  exact (integral_add (hF n) hi').symm

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
