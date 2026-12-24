import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets

/-! ONE UNINHABITED generic classical target: local weak-gradient covariance
under an actual C1 diffeomorphism of open plane sets. No physical energy,
collar estimate, trace error, spectral gap, or star comparison is included. -/

noncomputable section

open Set

namespace WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The ordinary derivative chain rule for distributional gradients. Total
functions outside the two open sets merely provide Lean function carriers;
all inverse, smoothness and range requirements are local to those sets. -/
def WeakCoordinateChangeTarget : Prop :=
  ∀ U V : Set Plane, IsOpen U → IsOpen V →
    ∀ F inverseF : Plane → Plane,
      ContDiffOn ℝ 1 F U → ContDiffOn ℝ 1 inverseF V →
      MapsTo F U V → MapsTo inverseF V U →
      (∀ p ∈ U, inverseF (F p) = p) → (∀ p ∈ V, F (inverseF p) = p) →
      ∀ u gx gy : Plane → ℂ, WeakGradientOn U u gx gy →
        WeakGradientOn V (u ∘ inverseF)
          (fun p => (fderiv ℝ inverseF p (1, 0)).1 • gx (inverseF p) +
            (fderiv ℝ inverseF p (1, 0)).2 • gy (inverseF p))
          (fun p => (fderiv ℝ inverseF p (0, 1)).1 • gx (inverseF p) +
            (fderiv ℝ inverseF p (0, 1)).2 • gy (inverseF p))

end WP.V5.Stage1.FermiCollar.ClassicalTargets
