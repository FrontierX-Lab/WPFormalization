import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStabilizerEquiv
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPointedConjugacy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAnalyticComparison

/-! Physical orbit classification with actual isotropy via analytic uniformization. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
local notation "P₁" => actualWPPeripheral g n hr
variable (ρ σ : MarkedRepresentation (actualWPPeripheral g n hr) 0)

open WP.V5.Local.WPSource

def UniformizesCurves : Prop :=
  ∀ (Y : Physical.Object g n) [Smooth Y.prestable.projection],
    ∃ r : MarkedRepresentation P₁ 0, UniformizedBy hr Y r

def AlgebraizesSurfaces : Prop :=
  ∀ r : MarkedRepresentation P₁ 0, ∃ (Y : Physical.Object g n)
    (_ : Smooth Y.prestable.projection), UniformizedBy hr Y r

variable (hu : UniformizesCurves hr) (ha : AlgebraizesSurfaces hr) (hm : AlgebraicMaps hr)

def orbitIdentification :
    Physical.Identification g
      (actualBorderedInversePrecompositionAction P₁ 0 (actualGeometricMarkingGroup P₁)) where
  proj Y h := physicalPoint hr Y (hu Y)
  classify Y Z h k := by
    change toModuli (hu Y).choose = toModuli (hu Z).choose ↔ _
    rw [UniformizedBy.equivalent hr _ _ (hu Y).choose_spec (hu Z).choose_spec]
    exact (pointedEquiv hr (C := Y) (C' := Z) hm).symm.nonempty_congr
  realize x := by
    let M := actualGeometricMarkingGroup P₁
    let K := actualBorderedInversePrecompositionAction P₁ 0 M
    induction x using Quot.inductionOn with
    | h r =>
      obtain ⟨Y, hY, hy⟩ := ha r
      refine ⟨Y, hY, UniformizedBy.unique hr _ r (hu Y).choose_spec hy, ?_⟩
      obtain ⟨e, he⟩ := hy
      exact ⟨(actualStabilizerEquiv hr r K).trans
        ((conjugateAut hr r e he).trans (pointedEquiv hr hm).symm)⟩

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
