import Papers.WP.Proof.Spectral.EisensteinResidue.IsolatedGraphResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SmallSpectralPoleFactor
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets

/-! Remove the original low spectral projection from the actual closed
graph resolvent, preserving its operator norm analytic continuation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta WP.V5.Spectral.OperatorFormCore
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)
open WP.V5.Stage1.RegularizedHeat.EisensteinResidue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unique small spectral point contributes its actual orthogonal
eigenspace projection. The projected bounded resolvent is analytic on the
full right half-plane of the original parameter. -/
theorem exists_rightHalfPlane_reduced_resolvent
    (A : H →ₗ.[ℂ] H) (hSelf : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (hNonreal : ∀ w : ℂ, w.im ≠ 0 → IsResolventAt A w)
    (v : ℝ) (hv : 0 ≤ v) (hvq : v < 1 / 4)
    (hEssential : essentialRealSpectrum A ⊆ Ici (1 / 4))
    (hSmall : ∀ t : ℝ, t < 1 / 4 → IsEigenvalue A t → t = v) :
    ∃ (P : H →L[ℂ] H) (Q : ℂ → H →L[ℂ] H),
      IsSelfAdjoint P ∧ (∀ x, P x ∈ eigenspace A v) ∧
      (∀ x ∈ eigenspace A v, P x = x) ∧
      AnalyticOnNhd ℂ Q (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z * (1 - z) ≠ (v : ℂ) →
        Q z = (partialResolvent A (z * (1 - z))).comp (1 - P) ∧
        partialResolvent A (z * (1 - z)) =
          ((v : ℂ) - z * (1 - z))⁻¹ • P + Q z := by
  classical
  let D : Set ℂ := {w | w.im ≠ 0 ∨ w.re < 1 / 4}
  have hOpen : IsOpen D :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl.union
      (isOpen_lt Complex.continuous_re continuous_const)
  have hvD : (v : ℂ) ∈ D := Or.inr (by simpa only [Complex.ofReal_re] using hvq)
  have hvE : v ∉ essentialRealSpectrum A := fun h => (not_le_of_gt hvq) (hEssential h)
  have hRes (w : ℂ) (hw : w ∈ D) (hwv : w ≠ (v : ℂ)) : IsResolventAt A w := by
    by_cases hi : w.im = 0
    · have hc : (w.re : ℂ) = w := Complex.ext (by simp) (by simpa using hi.symm)
      have hq : w.re < 1 / 4 := hw.resolve_left (fun hn => hn hi)
      have hOutside : w.re ∉ essentialRealSpectrum A :=
        fun h => (not_le_of_gt hq) (hEssential h)
      have hNo : w.re ∉ realSpectrum A := by
        intro hSpectral
        have hEig := ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue
          A hOutside).mp hSpectral).1
        apply hwv
        rw [← hc, hSmall w.re hq hEig]
      rw [← hc]
      by_contra bad
      exact hNo bad
    · exact hNonreal w hi
  obtain ⟨P, B, hP, hPmem, hPfix, hB, hLaurent⟩ :=
    exists_actual_graph_resolvent_laurent A hSelf hClosed hPos v hv hvE
  let Q₀ (w : ℂ) : H →L[ℂ] H :=
    if w = (v : ℂ) then B w else partialResolvent A w - ((v : ℂ) - w)⁻¹ • P
  have hAnalytic (w : ℂ) (hw : w ∈ D) : AnalyticAt ℂ Q₀ w := by
    by_cases he : w = (v : ℂ)
    · subst w
      apply hB.congr
      have hLocal := eventually_nhdsWithin_iff.mp hLaurent
      filter_upwards [hOpen.mem_nhds hvD, hLocal] with w hw hd
      by_cases hwv : w = (v : ℂ)
      · simp [Q₀, hwv]
      · have h := hd hwv (hRes w hw hwv)
        simp only [Q₀, ite_eq_right hwv, h, add_sub_cancel_left]
    · have hPole : AnalyticAt ℂ (fun z : ℂ => ((v : ℂ) - z)⁻¹) w :=
        (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr (Ne.symm he))
      have h := (partialResolvent_analyticAt A w (hRes w hw he)).sub
        (hPole.smul (analyticAt_const (v := P)))
      apply h.congr
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show w ∈ ({(v : ℂ)} : Set ℂ)ᶜ from he)] with z hz
      simp only [Q₀, ite_eq_right (show z ≠ (v : ℂ) from hz)]
      rfl
  let f (z : ℂ) : ℂ := z * (1 - z)
  have hf (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) : f z ∈ D := by
    by_cases hi : (f z).im = 0
    · exact Or.inr (right_real_spectral_parameter_lt_quarter z hz
        ((right_spectral_parameter_real_iff z hz).mp hi))
    · exact Or.inl hi
  refine ⟨P, Q₀ ∘ f, hP, hPmem, hPfix, ?_, ?_⟩
  · intro z hz
    exact (hAnalytic _ (hf z hz)).comp (analyticAt_id.mul (analyticAt_const.sub analyticAt_id))
  · intro z hz hne
    let w := f z
    have hRw := hRes w (hf z hz) hne
    have hRoot : (v : ℂ) - w ≠ 0 := sub_ne_zero.mpr hne.symm
    have hProj (x : H) : partialResolvent A w (P x) = ((v : ℂ) - w)⁻¹ • P x := by
      obtain ⟨hx,hAx⟩ := (mem_eigenspace_iff A v (P x)).mp (hPmem x)
      have h := partialResolvent_left A w hRw ⟨P x,hx⟩
      change partialResolvent A w (A ⟨P x,hx⟩ - w • P x) = P x at h
      rw [hAx, ← sub_smul, map_smul] at h
      have hh := congrArg (fun y : H => ((v : ℂ) - w)⁻¹ • y) h
      simpa only [smul_smul, inv_mul_cancel₀ hRoot, one_smul] using hh
    have hEval : Q₀ w = partialResolvent A w - ((v : ℂ) - w)⁻¹ • P := ite_eq_right hne
    constructor
    · change Q₀ w = (partialResolvent A w).comp (1 - P)
      rw [hEval]
      ext x
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, hProj]
      rfl
    · change partialResolvent A w = ((v : ℂ) - w)⁻¹ • P + Q₀ w
      rw [hEval]
      abel

end WP.V5.Spectral.SchulzeExact
