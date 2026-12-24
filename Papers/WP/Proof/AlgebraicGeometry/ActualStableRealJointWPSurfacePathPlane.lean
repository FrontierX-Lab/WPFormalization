import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathRemove
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathBetween
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingAdmissible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathOne
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSmooth

/-! Uniformize the compact fibre punctured at precisely the retained labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable (C : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth C.prestable.projection]

local notation "M" F:max => Surface h₊ F
local notation "Y" F:max => retainedCurve hr F
local notation "U₀" => uniformizes hr
local notation "ρ₀" F:max => Classical.choose (U₀ (Y F))
local notation "Γ₀" F:max => linearGroup (markedImage (ρ₀ F))
local notation "R₀" F:max => develop hr U₀ (Y F)

def deckGroup : CofiniteSurfaceGroup :=
  ⟨markedImage (ρ₀ C),(completeMarking (ρ₀ C)).property.cofinite⟩

def punctures : FN.PeripheralSystem (deckGroup hr C).val n :=
  markedImagePeripheral (completeMarking (ρ₀ C))

def filled : CompleteSurface (deckGroup hr C).val ≃ₜ M C :=
  (R₀ C).symm.toHomeomorph.trans (unlabel hr C).symm

theorem filled_marks (i : Fin n) :
    filled hr C (referenceCentre (punctures hr C) i) = marked h₊ i.succ := by
  change restorePoint hr C ((R₀ C).symm (markedCentre (ρ₀ C) i)) = _
  rw [← develop_mark hr U₀, Diffeomorph.symm_apply_apply]
  rfl

def planar := filled hr C ∘ referenceProjection (deckGroup hr C)

theorem planar_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (planar hr C) :=
  (restore_analytic hr C).comp (((R₀ C).symm.contMDiff.of_le (by simp)).comp
    (reference_analytic (deckGroup hr C)))

theorem planar_centre : ∃ z, planar hr C z = marked h₊ 0 := by
  apply (reference_range (punctures hr C) (filled hr C) _).mp
  intro i
  rw [filled_marks]
  intro he
  exact (Fin.succ_ne_zero i) (Orders.marks_injective (C := C)
    (congrArg Surface.point he.symm))

def centreLift : ℍ := (planar_centre hr C).choose

theorem centreLift_eq : planar hr C (centreLift hr C) = marked h₊ 0 :=
  (planar_centre hr C).choose_spec

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
