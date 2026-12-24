import Papers.WP.Proof.Analysis.Painleve.CCH.NativeACQEnergy

/-! A genuine local time coordinate on the same actual native solution.
The exact differential system underlying (16),(17)/(79),(80) is proved
on a neighborhood of each regular point. No global cycle or return-map
existence, square-root convention, or ACQ estimate is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeEnergy
open Complex Set Filter PainleveBorel
open WP.External.PainleveAnalytic
open scoped Topology

def nativeLocalTime (h : ℂ → ℂ) (x : ℂ) (ha : AnalyticAt ℂ h x)
    (hv : deriv h x ≠ 0) : ℂ → ℂ :=
  ha.hasStrictDerivAt.localInverse h (deriv h x) x hv

lemma nativeLocalTime_center (h : ℂ → ℂ) (x : ℂ) (ha : AnalyticAt ℂ h x)
    (hv : deriv h x ≠ 0) : nativeLocalTime h x ha hv (h x) = x :=
  HasStrictFDerivAt.localInverse_apply_image ..

lemma nativeLocalTime_analytic (h : ℂ → ℂ) (x : ℂ) (ha : AnalyticAt ℂ h x)
    (hv : deriv h x ≠ 0) : AnalyticAt ℂ (nativeLocalTime h x ha hv) (h x) :=
  ha.analyticAt_localInverse hv

/-- The actual local inverse has the inverse derivative at every sufficiently
nearby value, without assuming an inverse-coordinate field. -/
theorem nativeLocalTime_flow (h : ℂ → ℂ) (x : ℂ) (ha : AnalyticAt ℂ h x)
    (hv : deriv h x ≠ 0) :
    ∀ᶠ u in 𝓝 (h x), h (nativeLocalTime h x ha hv u) = u ∧
      AnalyticAt ℂ h (nativeLocalTime h x ha hv u) ∧
      deriv h (nativeLocalTime h x ha hv u) ≠ 0 ∧
      HasDerivAt (nativeLocalTime h x ha hv)
        (deriv h (nativeLocalTime h x ha hv u))⁻¹ u := by
  let X := nativeLocalTime h x ha hv
  have hleft : ∀ᶠ z in 𝓝 x, X (h z) = z :=
    HasStrictDerivAt.eventually_left_inverse (hf := ha.hasStrictDerivAt) (hf' := hv)
  have hright : ∀ᶠ u in 𝓝 (h x), h (X u) = u :=
    HasStrictDerivAt.eventually_right_inverse (hf := ha.hasStrictDerivAt) (hf' := hv)
  have ht : Tendsto X (𝓝 (h x)) (𝓝 x) := by
    simpa only [nativeLocalTime_center] using
      (nativeLocalTime_analytic h x ha hv).continuousAt.tendsto
  have hnz : ∀ᶠ z in 𝓝 x, deriv h z ≠ 0 :=
    ha.deriv.continuousAt.eventually_ne hv
  filter_upwards [hright, ht.eventually ha.eventually_analyticAt,
    ht.eventually hnz, ht.eventually hleft.eventually_nhds] with u hu hau hvu hlu
  refine ⟨hu,hau,hvu,?_⟩
  have hi := hau.hasStrictDerivAt.to_local_left_inverse hvu hlu
  simpa only [hu] using hi.hasDerivAt

/-- The exact original energy/time differential system on the actual
canonical solution. The branch velocity is the actual h', whose square
is the original cubic radicand; no principal-square-root equality is asserted. -/
theorem actualNativeEnergy_local_flow (side : Side) (x : ℂ)
    (hx : x / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution side) x)
    (hv : deriv (actualNativeSolution side) x ≠ 0) :
    let h := actualNativeSolution side
    let X := nativeLocalTime h x ha hv
    X (h x) = x ∧ AnalyticAt ℂ X (h x) ∧
      ∀ᶠ u in 𝓝 (h x), h (X u) = u ∧
        HasDerivAt X (deriv h (X u))⁻¹ u ∧
        HasDerivAt (fun v => actualNativeEnergy side (X v))
          (-2 * (deriv h (X u) / X u - (392 / 625 : ℂ) / (X u) ^ 4)) u ∧
        (deriv h (X u)) ^ 2 = u ^ 3 / 3 + u ^ 2 + actualNativeEnergy side (X u) := by
  let h := actualNativeSolution side
  let X := nativeLocalTime h x ha hv
  refine ⟨nativeLocalTime_center h x ha hv, nativeLocalTime_analytic h x ha hv, ?_⟩
  have ht : Tendsto X (𝓝 (h x)) (𝓝 x) := by
    simpa only [nativeLocalTime_center] using
      (nativeLocalTime_analytic h x ha hv).continuousAt.tendsto
  have hs : ∀ᶠ z : ℂ in 𝓝 x, z / (PainleveNativeActual.action : ℂ) ∈ slitPlane :=
    (show Continuous (fun z : ℂ => z / (PainleveNativeActual.action : ℂ)) by
      fun_prop).continuousAt.eventually (isOpen_slitPlane.mem_nhds hx)
  filter_upwards [nativeLocalTime_flow h x ha hv, ht.eventually hs] with u hu hsu
  rcases hu with ⟨hval,hau,hvu,hXu⟩
  change deriv h (X u) ≠ 0 at hvu
  refine ⟨hval,hXu,?_,?_⟩
  · have he := (actualNativeEnergy_hasDerivAt side (X u) hsu hau).comp u hXu
    have hc : nativeEnergyFlux h (X u) * (deriv h (X u))⁻¹ =
        -2 * (deriv h (X u) / X u - (392 / 625 : ℂ) / (X u) ^ 4) := by
      unfold nativeEnergyFlux
      field_simp [hvu, PainleveNativeActual.slit_input_ne_zero hsu]
      ring
    change HasDerivAt (fun v => actualNativeEnergy side (X v))
      (nativeEnergyFlux h (X u) * (deriv h (X u))⁻¹) u at he
    rwa [hc] at he
  · have hc := nativeEnergy_curve h (X u)
    rwa [hval] at hc

end WP.Analysis.PainleveNativeEnergy
