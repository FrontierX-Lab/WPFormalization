import Papers.WP.Proof.Spectral.NormalWeakH1.WeakH1
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Count

/-! UNINHABITED ordinary compact smooth variational target. The existing
normal objects, weak derivatives, actual mass/energy and actual smooth
positive PDE count are used literally. No paper/source conclusion is
declared, assumed or proved. There is no inhabitant, axiom or sorry. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Spectral.CompactPositiveMinmax
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.NetLowCount WP.V5.Spectral.NormalWeakH1
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Ordinary weak-H1 min--max on the SAME compact connected smooth
conformal surface. Finite dimensionality is an explicit normal premise
BEFORE finrank. All-vector mass detection prevents null-set fake modes.
The endpoint is inclusive and s=0 is retained. Exactly one possible
constant direction is subtracted; T need not contain that constant. -/
def CompactWeakH1PositiveMinmaxTarget : Prop :=
  ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
    (G : SmoothRealization X)
    (T : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ T]
    (Dx Dy : T →ₗ[ℝ] (ℕ → Plane → ℝ)),
    (∀ v : T, HasWeakH1Gradient X G.toConformalRealization v.val (Dx v) (Dy v)) →
    (∀ v : T, v.val =ᵐ[X.measure] 0 → v = 0) →
    ∀ s : ℝ, 0 ≤ s →
      (∀ v : T, weakEnergy X G.toConformalRealization (Dx v) (Dy v) ≤
        s * (∫ x, (v.val x) ^ 2 ∂X.measure)) →
      ((Module.finrank ℝ T - 1 : ℕ) : ℕ∞) ≤
        positiveEigenCount X G.toConformalRealization s

end WP.V5.Spectral.CompactPositiveMinmax
