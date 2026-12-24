import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.PhysicalFermiWeakEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange

/-! The exact approved LOCAL weak chain rule is instantiated on the actual
smooth Fermi map and inverse. All chart domains and derivative coefficients
were constructed above; no paper energy comparison is supplied by the leaf. -/

noncomputable section

open Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem actual_fermi_weakGradient_transport (ell lo hi : ℝ) (hell : ell ≠ 0)
    (u gx gy : Plane → ℂ) (hweak : WeakGradientOn (openCylinder lo hi) u gx gy) :
    WeakGradientOn (physicalFermiStrip ell lo hi) (u ∘ physicalFermiInverse ell)
      (fermiWeakGradientX ell gx gy) (fermiWeakGradientY ell gx gy) := by
  apply ApprovedClassical.weak_coordinate_change (openCylinder lo hi)
    (physicalFermiStrip ell lo hi)
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
      (isOpen_physicalFermiStrip ell lo hi) (fermiPlane ell) (physicalFermiInverse ell)
      (original_contDiff_fermiPlane ell).contDiffOn
      ((contDiffOn_physicalFermiInverse ell).mono inter_subset_left)
      (fermiPlane_maps_strip ell lo hi hell) (physicalFermiInverse_maps_strip ell lo hi)
      (fun p _ => physicalFermiInverse_fermiPlane ell hell p)
      (fun p hp => fermiPlane_physicalFermiInverse ell hell p hp.1) u gx gy hweak

end WP.V5.Stage1.FermiCollar
