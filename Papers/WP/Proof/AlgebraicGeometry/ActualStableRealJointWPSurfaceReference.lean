import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceFill
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMarked

/-! Capping the actual reference cusps restores precisely the original topological genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.CompleteFiniteType
open Surface.Capping

variable {n g : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

theorem reference_euler (D : ReferencePants R P g) :
    singularEuler (CompleteSurface R.val) = (2 : ℤ) - 2 * (g : ℤ) := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  have hf := actual_reference_native_finite_area R L₀
  have hg := actual_reference_geometricGenus R L₀ hf P D
  have hn := actual_cuspClass_card R.val L₀ P
  have he := geometric_euler Δ₀ hf
  change singularEuler (OrbitSurface Δ₀) =
    (2 : ℤ) - 2 * (geometricGenus Δ₀ hf : ℤ) - (cuspNumber Δ₀ : ℤ) at he
  have hg' : geometricGenus Δ₀ hf = g := hg
  have hn' : cuspNumber Δ₀ = n := hn
  rw [hg', hn'] at he
  let A := AddedCenters Δ₀
  let E : OrbitSurface Δ₀ ≃ₜ ↥(Aᶜ) :=
    (oldPoint_isOpenEmbedding Δ₀).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      unfold A
      rw [addedCenters_eq_compl_old, compl_compl]))
  let _ : Finite (ParabolicCuspClass Δ₀) := finite_parabolicCuspClass Δ₀ hf
  have ha : A.Finite := finite_range _
  have hc : A.ncard = n := by
    have hi : Function.Injective (newPoint Δ₀) := fun _ _ h => Sum.inr.inj h
    exact (Set.ncard_range_of_injective hi).trans hn
  have hu : FiniteBetti (OrbitSurface Δ₀) := RationalActualCoreEuler.orbit_finite Δ₀ hf
  have hx := (fill_points ha (hu.move E)).2
  rw [← singularEuler_homeomorph E, hc, he] at hx
  exact hx.trans (sub_add_cancel _ _)

theorem reference_model (D : ReferencePants R P g) :
    Nonempty (CompleteSurface R.val ≃ₜ WP.Topology.StandardOrientable.model g 0) := by
  let _ := reference_compact R
  obtain ⟨p, ⟨E⟩⟩ := Surface.closed_model (CompleteSurface R.val)
  have hp := (singularEuler_homeomorph E).trans (model_singular_euler p 0)
  have hg := reference_euler P D
  have he : p = g := by omega
  exact he ▸ Nonempty.intro E

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
