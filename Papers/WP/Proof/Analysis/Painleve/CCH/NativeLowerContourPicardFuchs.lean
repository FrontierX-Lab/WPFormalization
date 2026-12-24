import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourExactForm

/-! The original rho/4 operator for the same actual two-piece period.
No paper-C identification, boundary constant, or period equation is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

lemma nativeLowerContourPeriod_deriv {s : ℂ} (hs : s ∈ lowerContourDomain) :
    deriv nativeLowerContourPeriod s = nativeLowerContourReciprocalPeriod s / 2 :=
  (nativeLowerContourPeriod_hasDerivAt hs).deriv

theorem nativeLowerContourPeriod_second_hasDerivAt {s : ℂ} (hs : s ∈ lowerContourDomain) :
    HasDerivAt (deriv nativeLowerContourPeriod)
      (-(nativeRho s / 4) * nativeLowerContourPeriod s) s := by
  have hh := (nativeLowerContourReciprocalPeriod_hasDerivAt hs).div_const 2
  have he : (-nativeLowerContourCubicReciprocalPeriod s / 2) / 2 =
      -(nativeRho s / 4) * nativeLowerContourPeriod s := by
    rw [nativeLowerContourCubicReciprocalPeriod_eq hs]
    ring
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lowerContourDomain_open.mem_nhds hs] with q hq
  exact nativeLowerContourPeriod_deriv hq

theorem nativeLowerContourPeriod_picard_fuchs {s : ℂ} (hs : s ∈ lowerContourDomain) :
    deriv (deriv nativeLowerContourPeriod) s +
      (nativeRho s / 4) * nativeLowerContourPeriod s = 0 := by
  rw [(nativeLowerContourPeriod_second_hasDerivAt hs).deriv]
  ring

/-- Complete original numerical coefficient, with the actual period unchanged. -/
theorem nativeLowerContourPeriod_picard_fuchs_explicit {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    deriv (deriv nativeLowerContourPeriod) s +
      (5 / (12 * s * (3 * s + 4))) * nativeLowerContourPeriod s = 0 := by
  have he : nativeRho s / 4 = 5 / (12 * s * (3 * s + 4)) := by
    unfold nativeRho
    rw [div_div]
    congr 1
    ring
  simpa only [he] using nativeLowerContourPeriod_picard_fuchs hs

end WP.Analysis.PainleveNativeLowerContour
