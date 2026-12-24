import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Statements.ChainDefinitions

/-! The original numerical data for fixed-genus coefficient estimates. -/
set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open WP.External

/-- The complete Manin--Zograf normalization, with its real exponent unchanged. -/
def fixedGenusCuspScale (g n : ℕ) : ℝ :=
  (2*Real.pi^2)^(dimension g n) * (n.factorial : ℝ) *
    Real.rpow ((n : ℝ)+1) ((5*(g : ℝ)-7)/2) / xCritical^n

/-- Coefficients of each fixed marked geometric series. Unstable initial terms
are explicitly omitted, rather than treated with corrupted natural dimensions. -/
def fixedGenusMarkedCoefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p j : ℕ) : ℝ :=
  if Stable g (j+p) then
    cuspVolume G g (j+p)/((2*Real.pi^2)^(dimension g (j+p))*(j.factorial : ℝ))
  else 0

end WP.Task2.CoefficientsWindows
