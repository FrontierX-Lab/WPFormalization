import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Dictionary
import Papers.WP.Proof.External.Classical.SchulzeFunnel.Continuity
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SchulzeTargets
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.Uniqueness

/-! OWN positive/endpoint continuation splice. Every value is forced by
the actual Euler product; no new analytic function or endpoint field is
postulated. The base family comes from the precise approved source prior. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PinchingProof
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral ModelZeta Set
open scoped NNReal

def spliceContinuation (Z : Waist → ℂ → ℂ) (Zbase : ℝ≥0 → ℂ → ℂ)
    (s : ℝ≥0) (z : ℂ) : ℂ :=
  if hs : 0 < s.val then Z ⟨s.val, hs⟩ z else Zbase 0 z

theorem splice_positive (Z : Waist → ℂ → ℂ) (Zbase : ℝ≥0 → ℂ → ℂ) (s : Waist) :
    spliceContinuation Z Zbase ⟨s.val, s.property.le⟩ = Z s := by
  funext z
  unfold spliceContinuation
  exact dite_eq_left s.property

theorem splice_actual_continuation (Z : Waist → ℂ → ℂ) (Zbase : ℝ≥0 → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) (hbase : SchulzeExact.ActualContinuation Zbase) :
    SchulzeExact.ActualContinuation (spliceContinuation Z Zbase) := by
  intro s
  by_cases hs : 0 < s.val
  · have he : spliceContinuation Z Zbase s = Z ⟨s.val, hs⟩ := by
      funext z
      exact dite_eq_left hs
    rw [he]
    refine ⟨(hZ ⟨s.val, hs⟩).1.analyticOnNhd (rightHalfPlane_isOpen (1 / 2)), ?_⟩
    intro z hz
    exact (hZ ⟨s.val, hs⟩).2 z hz
  · have hzero : s = 0 := by
      apply Subtype.ext
      change s.val = 0
      exact le_antisymm (le_of_not_gt hs) s.property
    subst s
    have he : spliceContinuation Z Zbase 0 = Zbase 0 := by
      funext z
      exact dite_eq_right (by simp)
    rw [he]
    exact hbase 0

/-- ANY correctly normalized positive continuation has a genuine endpoint
extension whose Z/D is jointly continuous THROUGH pinching0. Euler uniqueness,
not an assumed parameter regularity field, identifies the positive branch. -/
theorem actual_positive_continuation_extends_jointly (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) :
    ∃ Zall : ℝ≥0 → ℂ → ℂ, SchulzeExact.ActualContinuation Zall ∧
      (∀ s : Waist, Zall ⟨s.val, s.property.le⟩ = Z s) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => Zall p.1 p.2 / SchulzeExact.sourceEdgeFactor p.1 p.2)
        {p | (1 / 2 : ℝ) < p.2.re} := by
  obtain ⟨Zbase, hbase, hjoint⟩ := SchulzePrior.joint_normalized_continuity
  let Zall := spliceContinuation Z Zbase
  have hAll : SchulzeExact.ActualContinuation Zall := splice_actual_continuation Z Zbase hZ hbase
  let Zpositive : Waist → ℂ → ℂ := fun s z => Zbase ⟨s.val, s.property.le⟩ z
  have hpositive : ActualZetaContinuation Zpositive := by
    intro s
    refine ⟨(hbase ⟨s.val, s.property.le⟩).1.differentiableOn, ?_⟩
    intro z hz
    exact (hbase ⟨s.val, s.property.le⟩).2 z hz
  have heq (s : ℝ≥0) (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) : Zall s z = Zbase s z := by
    by_cases hs : 0 < s.val
    · change spliceContinuation Z Zbase s z = _
      rw [spliceContinuation, dite_eq_left hs]
      exact actual_zeta_continuation_unique Z Zpositive hZ hpositive ⟨s.val, hs⟩ hz
    · have hzero : s = 0 := by
        apply Subtype.ext
        exact le_antisymm (le_of_not_gt hs) s.property
      subst s
      exact dite_eq_right (by simp)
  refine ⟨Zall, hAll, (fun s => splice_positive Z Zbase s), ?_⟩
  apply hjoint.congr
  intro p hp
  exact congrArg (fun w : ℂ => w / SchulzeExact.sourceEdgeFactor p.1 p.2) (heq p.1 p.2 hp)

theorem positive_spectral_polynomial (F : SchulzeExact.NormalSourceFamily) (s : Waist) (z : ℂ) :
    SchulzeExact.fullSmallSpectralPolynomial F ⟨s.val, s.property.le⟩ z =
      SchulzeProposal.actualSmallSpectralPolynomial (SchulzeExact.positiveFamily F) s z := rfl

theorem positive_small_finiteness (F : SchulzeExact.NormalSourceFamily)
    (hfinite : SchulzeExact.fullSmallSpectrumFinite F) :
    SchulzeProposal.actualSmallSpectrumFinite (SchulzeExact.positiveFamily F) := by
  intro s
  exact hfinite ⟨s.val, s.property.le⟩

end WP.V5.Spectral.PinchingProof
