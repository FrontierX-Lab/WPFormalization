import Papers.WP.Proof.Analysis.Painleve.CCH.ActualAntiStokesInitialJet

/-! The fixed rational two-scale profile and its actual forced native
residual. These identities do not assert tracking by an actual solution. -/
noncomputable section
namespace WP.Analysis.PainleveActualEntry
open Set Filter Complex Metric
open PainleveOrderedJumpActual PainleveSectorStable PainleveNativeActual
open scoped Topology

def entranceProfile (ξ : ℂ) : ℂ := 144 * ξ / (ξ - 12) ^ 2
def entranceProfileD1 (ξ : ℂ) : ℂ := -144 * (ξ + 12) / (ξ - 12) ^ 3
def entranceProfileD2 (ξ : ℂ) : ℂ := 288 * (ξ + 24) / (ξ - 12) ^ 4

lemma entranceProfile_hasDerivAt {ξ : ℂ} (hξ : ξ ≠ 12) :
    HasDerivAt entranceProfile (entranceProfileD1 ξ) ξ := by
  have h := (((hasDerivAt_id ξ).const_mul (144 : ℂ))).div
    (((hasDerivAt_id ξ).sub_const 12).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hξ))
  convert h using 1
  · rfl
  · unfold entranceProfileD1
    dsimp only [Pi.pow_apply, id_eq]
    field_simp
    ring

lemma entranceProfileD1_hasDerivAt {ξ : ℂ} (hξ : ξ ≠ 12) :
    HasDerivAt entranceProfileD1 (entranceProfileD2 ξ) ξ := by
  have h := (((hasDerivAt_id ξ).add_const 12).const_mul (-144 : ℂ)).div
    (((hasDerivAt_id ξ).sub_const 12).pow 3) (pow_ne_zero 3 (sub_ne_zero.mpr hξ))
  convert h using 1
  · rfl
  · unfold entranceProfileD2
    dsimp only [Pi.pow_apply, id_eq]
    field_simp
    ring

lemma entranceProfile_autonomous {ξ : ℂ} (hξ : ξ ≠ 12) :
    ξ ^ 2 * entranceProfileD2 ξ + ξ * entranceProfileD1 ξ =
      entranceProfile ξ + (entranceProfile ξ) ^ 2 / 2 := by
  unfold entranceProfile entranceProfileD1 entranceProfileD2
  field_simp
  ring

lemma entranceProfile_zero_energy {ξ : ℂ} (hξ : ξ ≠ 12) :
    (-ξ * entranceProfileD1 ξ) ^ 2 =
      entranceProfile ξ ^ 2 + entranceProfile ξ ^ 3 / 3 := by
  unfold entranceProfile entranceProfileD1
  field_simp
  ring

def entrancePhase (z : ℂ) : ℂ := nativeStokesMultiplier * nativeGauge z
def entranceModel (z : ℂ) : ℂ := entranceProfile (entrancePhase z)

lemma entrancePhase_hasDerivAt {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt entrancePhase (entrancePhase z * nativeLogDerivative z) z := by
  convert (nativeGauge_hasDerivAt hz).const_mul nativeStokesMultiplier using 1
  · rfl
  · unfold entrancePhase
    ring

lemma entranceModel_hasDerivAt {z : ℂ} (hz : z ∈ slitPlane)
    (hξ : entrancePhase z ≠ 12) :
    HasDerivAt entranceModel
      (entranceProfileD1 (entrancePhase z) * entrancePhase z * nativeLogDerivative z) z := by
  convert (entranceProfile_hasDerivAt hξ).comp z (entrancePhase_hasDerivAt hz) using 1
  · rfl
  · ring

lemma entranceModel_second_hasDerivAt {z : ℂ} (hz : z ∈ slitPlane)
    (hξ : entrancePhase z ≠ 12) :
    HasDerivAt (deriv entranceModel)
      (entranceProfileD2 (entrancePhase z) * (entrancePhase z * nativeLogDerivative z) ^ 2 +
        entranceProfileD1 (entrancePhase z) * entrancePhase z *
          (nativeLogDerivative z ^ 2 + 1 / (2 * z ^ 2))) z := by
  have he : deriv entranceModel =ᶠ[𝓝 z] fun w =>
      entranceProfileD1 (entrancePhase w) * entrancePhase w * nativeLogDerivative w := by
    have hc := (entrancePhase_hasDerivAt hz).continuousAt
    filter_upwards [isOpen_slitPlane.mem_nhds hz, hc.eventually_ne hξ] with w hw hξw
    exact (entranceModel_hasDerivAt hw hξw).deriv
  have hd := ((((entranceProfileD1_hasDerivAt hξ).comp z (entrancePhase_hasDerivAt hz)).mul
    (entrancePhase_hasDerivAt hz)).mul
      (nativeLogDerivative_hasDerivAt (slitPlane_ne_zero hz))).congr_of_eventuallyEq he
  convert hd using 1
  dsimp only [Function.comp_apply, Pi.mul_apply]
  ring

/-- The full original forced residual of the prescribed profile, with the
algebraic forcing and both inverse-coordinate corrections retained. -/
theorem entranceModel_native_residual {z : ℂ} (hz : z ∈ slitPlane)
    (hξ : entrancePhase z ≠ 12) :
    nativeResidual entranceModel z =
      entrancePhase z ^ 2 * entranceProfileD2 (entrancePhase z) / z +
        (entranceModel z + entranceModel z ^ 2 / 2) / (4 * z ^ 2) -
        (392 / 625 : ℂ) / z ^ 4 := by
  unfold nativeResidual
  rw [(entranceModel_hasDerivAt hz hξ).deriv,
    (entranceModel_second_hasDerivAt hz hξ).deriv]
  have ha := entranceProfile_autonomous hξ
  unfold entranceModel
  unfold nativeLogDerivative
  linear_combination (norm := skip) (1 + 1 / (4 * z ^ 2)) * ha
  field_simp [slitPlane_ne_zero hz]
  ring

end WP.Analysis.PainleveActualEntry
