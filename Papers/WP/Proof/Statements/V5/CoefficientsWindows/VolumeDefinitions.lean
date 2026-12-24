import Papers.WP.Proof.Statements.Boundary
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Volumes.BoundaryRatioAlgebra
import Papers.WP.Proof.Analysis.ChainProfilePrimitive
import Papers.WP.Proof.External.BoundaryVolumeComparison

/-! Literal definitions for the v5 coefficient/volume statements.
The source root in the boundary insertion is the continuous extension
r=2Delta, including r(y0)=0. The old raw strictly-positive-root selector
was only identified with 2Delta on the subcritical interval. -/
set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Set Filter Asymptotics MeasureTheory WP.External
open scoped Topology

def extendBoundaryLengths {p : ℕ} (n : ℕ) (L : Fin p → ℝ) : Fin n → ℝ :=
  fun i => if h : i.val<p then L ⟨i.val,h⟩ else 0

def geometricBoundaryGenerating (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (wpVolume G g (p+k) (extendBoundaryLengths (p+k) L) : ℂ)*z^k /
    ((2*(Real.pi : ℂ)^2)^(dimension g (p+k))*(k.factorial : ℂ))

def boundaryDoubleWeight {p : ℕ} (L : Fin p → ℝ) (Y : ℝ)
    (ab : (Fin p → ℕ) × (Fin p → ℕ)) : ℝ :=
  ∏ i, ((L i)^2/(4*Real.pi^2))^(ab.1 i+ab.2 i)*Y^(ab.1 i)*(2*Delta Y)^(ab.2 i) /
    ((ab.1 i).factorial*(ab.1 i+ab.2 i).factorial*(oddFactorial (ab.2 i) : ℝ))

def normalizedBoundaryInsertion (P : PsiTheory) (g p : ℕ)
    (L : Fin p → ℝ) (Y : ℝ) : ℝ :=
  ∑' ab : (Fin p → ℕ) × (Fin p → ℕ),
    profile P g (List.ofFn ab.2) Y * boundaryDoubleWeight L Y ab

def geometricNormalizedVolume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) : ℝ :=
  cuspVolume G g n / ((2*g+n-3).factorial*(4*Real.pi^2)^(2*g+n-3))

def planarCapSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (wpVolume G 0 (j+3) (fun i => if i.val=j+2 then L else 0) : ℂ) *
    z^(j+2)/((2*(Real.pi : ℂ)^2)^j*((j+2).factorial : ℂ))

def geometricBoundaryCoefficientMass (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (L : Fin p → ℝ)
    (x : ℝ) (k : ℕ) : ℝ :=
  wpVolume G g (p+k) (extendBoundaryLengths (p+k) L) * x^k /
    ((2*Real.pi^2)^(dimension g (p+k))*(k.factorial : ℝ)*
      (geometricBoundaryGenerating P G g p L x).re)

def geometricCuspCoefficientMass (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  cuspVolume G g (p+k) * x^k /
    ((2*Real.pi^2)^(dimension g (p+k))*(k.factorial : ℝ)*
      (iteratedDeriv p (Phi P g) x).re)

end WP.Task2.CoefficientsWindows
