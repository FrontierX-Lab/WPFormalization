import Papers.WP.Proof.Analysis.Painleve.ActualNativeGlobal

/-! The exact energy variable (14) of Costin--Costin--Huang 1205.0775v4.
It is not an asymptotically conserved quantity by itself. The forcing sign
is derived from the original native equation (3), without a numerical Stokes input. -/
noncomputable section
namespace WP.Analysis.PainleveNativeEnergy
open Complex Set Filter PainleveBorel
open WP.External.PainleveAnalytic
open scoped Topology

/-- The actual polynomial energy in native value/velocity coordinates. -/
def nativeEnergyPolynomial (u v : ℂ) : ℂ := v ^ 2 - u ^ 2 - u ^ 3 / 3

/-- Original energy s=(h')^2-h^2-h^3/3, on the same native function. -/
def nativeEnergy (h : ℂ → ℂ) (x : ℂ) : ℂ :=
  nativeEnergyPolynomial (h x) (deriv h x)

/-- The cubic curve relation fixes the radicand, without choosing a square-root branch. -/
lemma nativeEnergy_curve (h : ℂ → ℂ) (x : ℂ) :
    (deriv h x) ^ 2 = (h x) ^ 3 / 3 + (h x) ^ 2 + nativeEnergy h x := by
  unfold nativeEnergy nativeEnergyPolynomial
  ring

/-- The exact native energy flux, including the original positive forcing contribution. -/
def nativeEnergyFlux (h : ℂ → ℂ) (x : ℂ) : ℂ :=
  -2 * (deriv h x) ^ 2 / x + (784 / 625 : ℂ) * deriv h x / x ^ 4

lemma nativeEnergy_analyticAt {h : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ h x) :
    AnalyticAt ℂ (nativeEnergy h) x := by
  exact ((ha.deriv.pow 2).sub (ha.pow 2)).sub ((ha.pow 3).div_const (c := 3))

/-- Reusable exact differential identity for the literal original native ODE. -/
theorem nativeEnergy_hasDerivAt {h : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ h x)
    (hode : deriv (deriv h) x + deriv h x / x - h x - (h x) ^ 2 / 2 -
      (392 / 625 : ℂ) / x ^ 4 = 0) :
    HasDerivAt (nativeEnergy h) (nativeEnergyFlux h x) x := by
  have hu := ha.differentiableAt.hasDerivAt
  have hv := ha.deriv.differentiableAt.hasDerivAt
  have hh := ((hv.pow 2).sub (hu.pow 2)).sub ((hu.pow 3).div_const 3)
  convert hh using 1
  · rfl
  · dsimp only [nativeEnergyFlux]
    linear_combination -2 * deriv h x * hode

/-- Actual canonical energy; neither the function nor its global PI realization is replaced. -/
def actualNativeEnergy (side : Side) : ℂ → ℂ := nativeEnergy (actualNativeSolution side)

theorem actualNativeEnergy_hasDerivAt (side : Side) (x : ℂ)
    (hx : x / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution side) x) :
    HasDerivAt (actualNativeEnergy side) (nativeEnergyFlux (actualNativeSolution side) x) x :=
  nativeEnergy_hasDerivAt ha (actualNativeSolution_ode side x hx ha)

lemma actualNativeEnergy_deriv (side : Side) (x : ℂ)
    (hx : x / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution side) x) :
    deriv (actualNativeEnergy side) x = nativeEnergyFlux (actualNativeSolution side) x :=
  (actualNativeEnergy_hasDerivAt side x hx ha).deriv

end WP.Analysis.PainleveNativeEnergy
