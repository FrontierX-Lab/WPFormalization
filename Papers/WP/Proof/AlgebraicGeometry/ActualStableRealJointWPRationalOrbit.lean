import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalArrows

/-! Genus-zero pointed isotropy and orbit identification without a GAGA hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods.Filling

variable {n : ℕ} (hr : 2 < 2 * 0 + n)
variable {C C' : StableMarkedCurveFamily G₀ 0 n}
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]

theorem genusZero_pointed_subsingleton : Subsingleton (PointedEquiv hr C C') := by
  constructor
  intro e f
  apply Subtype.ext
  ext x : 1
  apply Surface.ext
  exact (Sphere.induced hr e x).symm.trans (Sphere.induced hr f x)

local notation "P₁" => actualWPPeripheral 0 n hr

def genusZero_orbitIdentification (hu : UniformizesCurves hr) (ha : AlgebraizesSurfaces hr) :
    Physical.Identification 0
      (actualBorderedInversePrecompositionAction P₁ 0 (actualGeometricMarkingGroup P₁)) where
  proj Y h := physicalPoint hr Y (hu Y)
  classify Y Z h k := by
    change toModuli (hu Y).choose = toModuli (hu Z).choose ↔ _
    rw [UniformizedBy.equivalent hr _ _ (hu Y).choose_spec (hu Z).choose_spec]
    exact (genusZero_pointedEquiv hr (C := Y) (C' := Z)).symm.nonempty_congr
  realize x := by
    let M := actualGeometricMarkingGroup P₁
    let K := actualBorderedInversePrecompositionAction P₁ 0 M
    induction x using Quot.inductionOn with
    | h r =>
      obtain ⟨Y, hY, hy⟩ := ha r
      refine ⟨Y, hY, UniformizedBy.unique hr _ r (hu Y).choose_spec hy, ?_⟩
      obtain ⟨e, he⟩ := hy
      exact ⟨(actualStabilizerEquiv hr r K).trans
        ((conjugateAut hr r e he).trans (genusZero_pointedEquiv hr).symm)⟩

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
