import Papers.WP.Proof.Spectral.ActualWPHeatTail.AbsoluteOrbitalTail
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Uniform summable domination by one ACTUAL positive real heat time.
This proves continuity of the whole complex orbital tail, rather than
postulating the regularity needed to exchange dense and compact suprema. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.HeatSupTail
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

theorem gaussian_is_real_heat_norm (c : ℝ) (hc : 0 < c) :
    ∃ t D : ℝ, 0 < t ∧ 0 < D ∧ ∀ u : ℝ,
      Real.exp (-c * u ^ 2) = D * ‖geodesicHeatKernel (t : ℂ) u‖ := by
  let t : ℝ := 1 / (4 * c)
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  let D := Real.sqrt (4 * Real.pi * t) / Real.exp (-t / 4)
  refine ⟨t, D, ht, by dsimp [D]; positivity, ?_⟩
  intro u
  have he : (1 / (4 * (t : ℂ))).re = c := by
    have he : (1 / (4 * (t : ℂ))) = (c : ℂ) := by
      dsimp [t]
      push_cast
      field_simp
    rw [he]
    rfl
  rw [geodesicHeatKernel_norm, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, he]
  rw [show -t / 4 - u ^ 2 * c = -t / 4 + (-c * u ^ 2) by ring, Real.exp_add]
  dsimp [D]
  field_simp

theorem compact_kernel_real_heat_domination (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 < z.re) :
    ∃ t D : ℝ, 0 < t ∧ 0 < D ∧ ∀ z ∈ K, ∀ u : ℝ,
      ‖geodesicHeatKernel z u‖ ≤ D * ‖geodesicHeatKernel (t : ℂ) u‖ := by
  obtain ⟨C, c, hC, hc, hbound⟩ := geodesicHeatKernel_uniform_gaussian K hK hKre
  obtain ⟨t, D, ht, hD, he⟩ := gaussian_is_real_heat_norm c hc
  refine ⟨t, C * D, ht, mul_pos hC hD, ?_⟩
  intro z hz u
  exact (hbound z hz u).trans_eq (by rw [he u]; ring)

lemma geodesicHeatKernel_continuousAt (u : ℝ) (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt (fun w : ℂ => geodesicHeatKernel w u) z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    exact (lt_irrefl (0 : ℝ)) hz
  have hd0 : (4 : ℂ) * (Real.pi : ℂ) * z ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz0
  have hdc : ContinuousAt (fun w : ℂ => Complex.sqrt (4 * (Real.pi : ℂ) * w)) z := by
    have hb : ContinuousAt (fun w : ℂ => 4 * (Real.pi : ℂ) * w) z :=
      continuousAt_const.mul continuousAt_id
    have hre : 0 ≤ (4 * (Real.pi : ℂ) * z).re := by
      norm_num [Complex.mul_re]
      positivity
    exact (Complex.continuousAt_sqrt (Or.inl hre)).comp hb
  have hds : Complex.sqrt (4 * (Real.pi : ℂ) * z) ≠ 0 := by
    intro h
    have he := principal_sqrt_norm (4 * (Real.pi : ℂ) * z)
    rw [h, norm_zero] at he
    have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr hd0)
    linarith
  have hi : ContinuousAt (fun w : ℂ => (u : ℂ) ^ 2 / (4 * w)) z :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (by norm_num) hz0)
  unfold geodesicHeatKernel
  exact ((continuousAt_id.neg.div_const 4).sub hi).cexp.div hdc hds

lemma cutoff_norm_compare (ell : ℝ) (chi : ℝ → ℝ) (n : ℕ) (z w : ℂ) (D : ℝ)
    (hkernel : ‖geodesicHeatKernel z (((n : ℝ) + 1) * ell)‖ ≤
      D * ‖geodesicHeatKernel w (((n : ℝ) + 1) * ell)‖) :
    ‖cutoffHeatRepetition ell chi z n‖ ≤ D * ‖cutoffHeatRepetition ell chi w n‖ := by
  unfold cutoffHeatRepetition
  simp only [norm_div, norm_mul]
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkernel
    (norm_nonneg (((ell * (1 - chi (((n : ℝ) + 1) * ell))) : ℝ) : ℂ)))
      (norm_nonneg ((Real.sinh ((((n : ℝ) + 1) * ell) / 2)) : ℂ))
  convert h using 1
  ring

theorem actual_orbital_cutoff_continuousOn
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 < z.re) (R : ℝ) (hR : 2 ≤ R)
    (chi : ℝ → ℝ) (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1)
    (hone : ∀ u, 0 ≤ u → u ≤ R → chi u = 1) :
    ContinuousOn (actualHeatOrbitalTail Gamma chi) K := by
  obtain ⟨t, D, ht, _hD, hbound⟩ := compact_kernel_real_heat_domination K hK hKre
  obtain ⟨C, c, hC, hc, htail⟩ := actual_orbital_absolute_heat_gaussian_tail {(t : ℂ)}
    isCompact_singleton (by
      intro z hz
      simpa only [mem_singleton_iff.mp hz, Complex.ofReal_re] using ht)
  have hs := (htail Gamma hf R hR chi hchi hone (t : ℂ) (mem_singleton _)).1.mul_left D
  unfold actualHeatOrbitalTail
  refine continuousOn_tsum ?_ hs ?_
  · intro p z hz
    unfold cutoffHeatRepetition
    exact (continuousWithinAt_const.mul
      (geodesicHeatKernel_continuousAt _ z (hKre z hz)).continuousWithinAt).div_const _
  · intro p z hz
    exact cutoff_norm_compare _ chi p.2 z (t : ℂ) D (hbound z hz _)

end WP.V5.Stage1.RegularizedHeat.HeatSupTail
