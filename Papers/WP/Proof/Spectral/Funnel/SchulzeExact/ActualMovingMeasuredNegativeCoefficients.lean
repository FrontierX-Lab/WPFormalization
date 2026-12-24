import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalGreenNegativeMatrix
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingReducedResolvent

/-! Exact signed physical band matrices determine the matrix
coefficients of the original moving reduced resolvent. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace
open scoped Topology NNReal UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.OperatorFormCore

private theorem literal_negative_original_resolvent_band_bound (s : ℝ≥0) (r : ℝ) (hr : 1 < r)
    (v : normalSourceHilbert literalNormalSourceFamily s) :
    ‖partialResolvent (normalSourceOperator literalNormalSourceFamily s)
      ((r : ℂ) * (1 - (r : ℂ))) v‖ ≤ ‖v‖ / (r*(r-1)) := by
  let F := literalNormalSourceFamily
  let : DiscreteTopology (sourceGroup s) := F.discrete s
  let : IsCancelSMul (sourceGroup s) ℍ := F.free s
  let A := normalSourceOperator F s
  let β := (r : ℂ) * (1 - (r : ℂ))
  let R := partialResolvent A β
  have hβ : β = ((-(r*(r-1)) : ℝ) : ℂ) := by
    dsimp only [β]
    push_cast
    ring
  have hneg : -(r*(r-1)) < 0 := neg_lt_zero.mpr (mul_pos (zero_lt_one.trans hr) (sub_pos.mpr hr))
  have hRes : IsResolventAt A β := by
    -- The exact original graph is self-adjoint and nonnegative.
    by_contra hn
    have hBad : -(r*(r-1)) ∈ realSpectrum A := by
      change ¬ IsResolventAt A (((-(r*(r-1))) : ℝ) : ℂ)
      rwa [← hβ]
    have hAdj : IsSelfAdjoint A := laplacian_selfAdjoint (sourceGroup s) (F.graph s)
    have hPos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : normalSourceHilbert F s) (A x)).re :=
      laplacian_nonnegative (sourceGroup s) (F.graph s)
    exact hneg.not_ge (nonnegative_selfAdjoint_realSpectrum_subset A hAdj
      (laplacian_isClosed (sourceGroup s) (F.graph s)) hPos hBad)
  have hRight (f : normalSourceHilbert F s) :
      ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - ((-(r*(r-1)) : ℝ) : ℂ) • R f = f := by
    rw [← hβ]
    exact partialResolvent_right A β hRes f
  simpa only [neg_neg] using negative_resolvent_apply_bound A
    (laplacian_nonnegative (sourceGroup s) (F.graph s)) (-(r*(r-1))) hneg R hRight v

/-- The original negative resolvent coefficients follow from their
genuine signed two-point differences by a uniformly vanishing negative test. -/
theorem continuous_actual_negative_coefficient_from_signed_green
    {T : Type*} [TopologicalSpace T] (s : T → ℝ≥0)
    (u v : ∀ t : T, normalSourceHilbert literalNormalSourceFamily (s t))
    (M : ℝ) (hM₀ : 0 ≤ M) (hM : ∀ t, ‖u t‖ * ‖v t‖ ≤ M)
    (hSigned : ∀ r w : ℝ, 1 < r → 1 < w → Continuous (fun t =>
      let A := normalSourceOperator literalNormalSourceFamily (s t)
      inner ℂ (u t) (partialResolvent A ((r : ℂ) * (1 - (r : ℂ))) (v t) -
        partialResolvent A ((w : ℂ) * (1 - (w : ℂ))) (v t))))
    (r : ℝ) (hr : 1 < r) :
    Continuous (fun t => inner ℂ (u t) (partialResolvent
      (normalSourceOperator literalNormalSourceFamily (s t)) ((r : ℂ) * (1 - (r : ℂ))) (v t))) := by
  let w (n : ℕ) := (n : ℝ)+2
  have hw (n : ℕ) : 1 < w n := by
    dsimp only [w]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  let F (t : T) := inner ℂ (u t) (partialResolvent
    (normalSourceOperator literalNormalSourceFamily (s t)) ((r : ℂ)*(1-(r : ℂ))) (v t))
  let G (n : ℕ) (t : T) := inner ℂ (u t) (partialResolvent
    (normalSourceOperator literalNormalSourceFamily (s t)) ((r : ℂ)*(1-(r : ℂ))) (v t) -
    partialResolvent (normalSourceOperator literalNormalSourceFamily (s t))
      ((w n : ℂ)*(1-(w n : ℂ))) (v t))
  have hConv : TendstoUniformly G F atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hLimit : Tendsto (fun n => M / w n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [hLimit.eventually (Iio_mem_nhds hε)] with n hn t
    rw [dist_eq_norm]
    dsimp only [F,G]
    rw [inner_sub_right,sub_sub_cancel]
    have hDen : w n ≤ w n * (w n-1) := by
      have h2 : 2 ≤ w n := by
        dsimp only [w]
        linarith only [Nat.cast_nonneg (α := ℝ) n]
      exact le_mul_of_one_le_right (le_of_lt (zero_lt_one.trans (hw n))) (by linarith)
    have hwP : 0 < w n := zero_lt_one.trans (hw n)
    have hwD : 0 < w n * (w n - 1) := mul_pos hwP (sub_pos.mpr (hw n))
    have hh := literal_negative_original_resolvent_band_bound (s t) (w n) (hw n) (v t)
    refine lt_of_le_of_lt ?_ hn
    calc
      _ ≤ ‖u t‖ * ‖partialResolvent
          (normalSourceOperator literalNormalSourceFamily (s t))
          ((w n : ℂ) * (1 - (w n : ℂ))) (v t)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u t‖ * (‖v t‖ / (w n * (w n - 1))) :=
        mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = (‖u t‖ * ‖v t‖) / (w n * (w n - 1)) := (mul_div_assoc _ _ _).symm
      _ ≤ M / (w n * (w n - 1)) := div_le_div_of_nonneg_right (hM t) hwD.le
      _ ≤ M / w n := div_le_div_of_nonneg_left hM₀ hwP hDen
  exact hConv.continuous (Frequently.of_forall fun n => hSigned r (w n) hr (hw n))

/-- The exact two-real-point differences on the actual physical band,
together with the actual moving inner product, suffice for the full
joint reduced resolvent matrix coefficient. -/
theorem continuous_actual_reduced_coefficient_from_signed_green
    {T : Type*} [TopologicalSpace T] (s : T → ℝ≥0) (hs : Continuous s)
    (u v : ∀ t : T, normalSourceHilbert literalNormalSourceFamily (s t))
    (M : ℝ) (hM₀ : 0 ≤ M) (hM : ∀ t, ‖u t‖ * ‖v t‖ ≤ M)
    (hPair : Continuous (fun t => inner ℂ (u t) (v t)))
    (hSigned : ∀ r w : ℝ, 1 < r → 1 < w → Continuous (fun t =>
      let A := normalSourceOperator literalNormalSourceFamily (s t)
      inner ℂ (u t) (partialResolvent A ((r : ℂ)*(1-(r : ℂ))) (v t) -
        partialResolvent A ((w : ℂ)*(1-(w : ℂ))) (v t)))) :
    Continuous (fun p : T × RightSpectralParameter =>
      inner ℂ (u p.1) (normalSourceReducedResolvent literalNormalSourceFamily (s p.1) p.2.val
        (v p.1))) :=
  continuous_actual_normal_reduced_resolvent_coefficient literalNormalSourceFamily s hs u v M hM hPair
    (continuous_actual_negative_coefficient_from_signed_green s u v M hM₀ hM hSigned)

end WP.V5.Spectral.SchulzeExact
