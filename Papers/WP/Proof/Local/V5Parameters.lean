import Papers.WP.Proof.Statements.Parameter

/-! Exact scalar parameters reused in the local factorial laws. Carrier fiber
integrals and WP laws are not supplied by these scalar definitions. -/

noncomputable section
namespace WP.V5.Local

def localP : ℝ := 2 * Real.pi ^ 2

def localX (rho : ℝ) : ℝ := WP.XR (WP.densityY rho)

def areaDensity (rho : ℝ) : ℝ := 2 * Real.pi * (2 + rho)

def boundaryProfile (rho L : ℝ) : ℝ := WP.boundaryFactor (WP.densityY rho) L

def capSubcriticalExponent (rho : ℝ) : ℝ := Real.log (WP.xCritical / localX rho)

end WP.V5.Local
