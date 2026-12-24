import Mathlib
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax

/-! Classical weak maximum principle only. Source: Sung-Jin Oh,
Lecture notes for Math222A, March19,2024, Theorem4.11(1), physical PDFp63:
https://mathsite.math.berkeley.edu/~sjoh/pdfs/notes-math222a.pdf
The real harmonic function is C2 in the bounded open set and continuous on
its closure; no boundary regularity or connectivity is required for the weak
principle. This primitive contains no slit geometry or paper estimate. -/
noncomputable section
namespace WP.External.V5Classical
open Set InnerProductSpace Metric Filter
open scoped Topology

/-- A real harmonic function at a local maximum is locally constant.
The harmonic conjugate gives a holomorphic function whose exponential
has modulus exactly the exponential of the original real function. -/
theorem harmonic_eventually_eq_of_isLocalMax {u : ℂ → ℝ} {z : ℂ}
    (hu : HarmonicAt u z) (hmax : IsLocalMax u z) : ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_setOfPred_harmonicAt u).mem_nhds hu)
  have hBall : HarmonicOnNhd u (ball z r) := fun w hw => hsub hw
  obtain ⟨F, hF, hRe⟩ := hBall.exists_analyticOnNhd_ball_re_eq
  let f : ℂ → ℂ := fun w => Complex.exp (F w)
  have hz : z ∈ ball z r := mem_ball_self hr
  have hBallEv : ∀ᶠ w in 𝓝 z, w ∈ ball z r := ball_mem_nhds z hr
  have hDiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
    hBallEv.mono fun w hw => Complex.differentiable_exp.differentiableAt.comp w
      (hF w hw).differentiableAt
  have hNorm : IsLocalMax (norm ∘ f) z := by
    filter_upwards [hBallEv, hmax] with w hw h
    change ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
    rw [Complex.norm_exp, Complex.norm_exp, (show (F w).re = u w from hRe hw), (show (F z).re = u z from hRe hz)]
    exact Real.exp_le_exp.mpr h
  filter_upwards [hBallEv, Complex.norm_eventually_eq_of_isLocalMax hDiff hNorm] with w hw h
  change ‖Complex.exp (F w)‖ = ‖Complex.exp (F z)‖ at h
  rw [Complex.norm_exp, Complex.norm_exp, (show (F w).re = u w from hRe hw), (show (F z).re = u z from hRe hz)] at h
  exact Real.exp_injective h

theorem harmonic_weak_maximum (D : Set ℂ) (u : ℂ → ℝ) (M : ℝ)
    (hD : IsOpen D) (hbounded : Bornology.IsBounded D)
    (hu : HarmonicOnNhd u D) (hcontinuous : ContinuousOn u (closure D))
    (hboundary : ∀ z ∈ frontier D,u z ≤ M) : ∀ z ∈ D,u z ≤ M := by
  intro z hz
  by_contra! hzM
  have hK : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨z, subset_closure hz⟩ hcontinuous
  have hM : M < u p := hzM.trans_le (hmax (subset_closure hz))
  let S := closure D ∩ u ⁻¹' {u p}
  have hSp : p ∈ S := ⟨hp, rfl⟩
  have hClosed : IsClosed S := hcontinuous.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hSD : S ⊆ D := by
    rintro w ⟨hw, hwEq⟩
    by_contra hwD
    have hwFront : w ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hw, hwD⟩
    have hwLe := hboundary w hwFront
    change u w = u p at hwEq
    rw [hwEq] at hwLe
    exact hM.not_ge hwLe
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun w hw => by
    have hwD := hSD hw
    have hwEq : u w = u p := hw.2
    have hLocal : IsLocalMax u w := by
      filter_upwards [hD.mem_nhds hwD] with v hv
      exact (hmax (subset_closure hv)).trans_eq hwEq.symm
    filter_upwards [hD.mem_nhds hwD, harmonic_eventually_eq_of_isLocalMax (hu w hwD) hLocal]
      with v hv hEq
    exact ⟨subset_closure hv, hEq.trans hwEq⟩
  have hUniv : S = univ := (show IsClopen S from ⟨hClosed, hOpen⟩).eq_univ ⟨p, hSp⟩
  have hU := hbounded.subset hSD
  rw [hUniv] at hU
  exact (NormedSpace.unbounded_univ ℝ ℂ) hU

end WP.External.V5Classical
