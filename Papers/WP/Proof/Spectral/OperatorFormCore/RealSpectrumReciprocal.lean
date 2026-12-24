import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeSpectrum
import Papers.WP.Proof.Spectral.OperatorFormCore.DiscreteSpectrumBelowEssential
import Mathlib.Topology.DiscreteSubset

/-! The nonnegative partial spectrum is compact on bounded intervals through
the bounded inverse at minus one. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped Topology

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact reciprocal spectral equivalence for the original closed partial
operator and its bounded inverse at minus one. -/
theorem mem_realSpectrum_iff_reciprocal_mem
    (A : H →ₗ.[ℂ] H) (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hRight : ∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ + R y = y)
    (hLeft : ∀ v : A.domain, R (A v + (v : H)) = (v : H))
    (value : ℝ) (hv : value + 1 ≠ 0) :
    value ∈ realSpectrum A ↔ (value + 1)⁻¹ ∈ spectrum ℝ R := by
  let a := (value + 1)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hv
  have hShift : (-1 : ℂ) + (a : ℂ)⁻¹ = (value : ℂ) := by
    rw [show a = (value + 1)⁻¹ from rfl, ← Complex.ofReal_inv, inv_inv,
      Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hRright (y : H) : ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ - (-1 : ℂ) • R y = y := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hRight y
  have hRleft (x : A.domain) : R (A x - (-1 : ℂ) • (x : H)) = (x : H) := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hLeft x
  constructor
  · intro h
    have hc : (a : ℂ) ∈ spectrum ℂ R := by
      by_contra hn
      apply h
      rw [← hShift]
      exact bounded_resolvent_inverse_shift_of_notMem_spectrum A (-1) _ (Complex.ofReal_ne_zero.mpr ha)
        R hRright hRleft hn
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hR.spectrumRestricts.apply_mem hc
  · intro ha' hv'
    have hc : (a : ℂ) ∈ spectrum ℂ R := spectrum.algebraMap_mem ℂ ha'
    exact bounded_resolvent_inverse_notMem_spectrum A (-1) _ (Complex.ofReal_ne_zero.mpr ha)
      R hRright hRleft (hShift ▸ (hv' : IsResolventAt A (value : ℂ))) hc

/-- On each compact nonnegative real window the true partial spectrum is compact. -/
theorem isCompact_nonnegative_realSpectrum_window
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (t : ℝ) : IsCompact (realSpectrum A ∩ Icc (0 : ℝ) t) := by
  obtain ⟨R, hRight, hLeft, hR, _⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hPos
  let φ (x : ℝ) := (max x 0 + 1)⁻¹
  have hCont : Continuous φ :=
    ((continuous_id.max continuous_const).add continuous_const).inv₀ (fun x =>
      ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right x 0) zero_lt_one))
  have hEq : realSpectrum A ∩ Icc (0 : ℝ) t =
      (Icc (0 : ℝ) t) ∩ φ ⁻¹' spectrum ℝ R := by
    ext x
    constructor
    · intro h
      refine ⟨h.2, ?_⟩
      change (max x 0 + 1)⁻¹ ∈ spectrum ℝ R
      rw [max_eq_left h.2.1]
      exact (mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft x
        (ne_of_gt (add_pos_of_nonneg_of_pos h.2.1 zero_lt_one))).mp h.1
    · intro h
      have h' : (max x 0 + 1)⁻¹ ∈ spectrum ℝ R := h.2
      rw [max_eq_left h.1.1] at h'
      exact ⟨(mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft x
        (ne_of_gt (add_pos_of_nonneg_of_pos h.1.1 zero_lt_one))).mpr h', h.1⟩
  rw [hEq]
  exact isCompact_Icc.inter_right ((spectrum.isClosed (𝕜 := ℝ) R).preimage hCont)

/-- Strictly below any empty essential window, the closed real spectral window
of a nonnegative self-adjoint operator has only finitely many points. -/
theorem finite_nonnegative_realSpectrum_window_below_essential
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (t τ : ℝ) (ht : t < τ) (hEss : essentialRealSpectrum A ∩ Iio τ = ∅) :
    (realSpectrum A ∩ Icc (0 : ℝ) t).Finite := by
  apply (isCompact_nonnegative_realSpectrum_window A hA hClosed hPos t).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hNo : x ∉ essentialRealSpectrum A := by
    intro he
    have hI : x ∈ essentialRealSpectrum A ∩ Iio τ := ⟨he, hx.2.2.trans_lt ht⟩
    rw [hEss] at hI
    exact hI
  obtain ⟨_, _, ε, hε, hI⟩ :=
    (mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hNo).mp hx.1
  refine ⟨Ioo (x - ε) (x + ε), isOpen_Ioo, ?_⟩
  ext y
  constructor
  · intro hy
    have h : y ∈ realSpectrum A ∩ Ioo (x - ε) (x + ε) := ⟨hy.2.1, hy.1⟩
    rwa [hI] at h
  · intro hy
    have he : y = x := hy
    subst y
    exact ⟨⟨by linarith, by linarith⟩, hx⟩

/-- A nonnegative real window below the essential threshold leaves a true
open interval immediately above any prescribed interior cutoff. -/
theorem exists_realSpectrum_gap_above_below_essential
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (t τ : ℝ) (ht₀ : 0 ≤ t) (ht : t < τ) (hEss : essentialRealSpectrum A ∩ Iio τ = ∅) :
    ∃ w, t < w ∧ w < τ ∧ realSpectrum A ∩ Ioo t w = ∅ := by
  let v := (t+τ)/2
  have hv : t < v ∧ v < τ := by dsimp only [v]; constructor <;> linarith
  let F := (realSpectrum A ∩ Icc 0 v) \ {t}
  have hF : F.Finite :=
    (finite_nonnegative_realSpectrum_window_below_essential A hA hClosed hPos v τ hv.2 hEss).subset
      sdiff_subset
  have htF : t ∈ Fᶜ := by intro ht; exact ht.2 rfl
  have hN := hF.isClosed.isOpen_compl.mem_nhds htF
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hN
  let m := min (δ/2) (v-t)
  have hm : 0 < m := lt_min (half_pos hδ) (sub_pos.mpr hv.1)
  let w := t + m
  have hw : w ≤ v := by
    have h := min_le_right (δ/2) (v-t)
    dsimp only [w,m]
    linarith
  refine ⟨w, by dsimp only [w]; linarith, hw.trans_lt hv.2, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxF : x ∈ F :=
    ⟨⟨hx.1, ⟨ht₀.trans hx.2.1.le, (hx.2.2.trans_le hw).le⟩⟩, hx.2.1.ne'⟩
  have hxB : x ∈ ball t δ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.2.1)]
    have h := min_le_left (δ/2) (v-t)
    have hh := hx.2.2
    dsimp only [w,m] at hh
    linarith
  exact hBall hxB hxF

end WP.V5.Spectral.OperatorFormCore
