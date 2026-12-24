import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceUniformization
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp

/-! A representation preserves the Euler characteristic after filling all marked ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Topology WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex Surface.Capping

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀


theorem cap_euler (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) :
    singularEuler (CompleteSurface R.val) =
      singularEuler (OrbitSurface (linearGroup R.val)) + n := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := discreteLinear R.val
  let : IsCancelSMul l.group ℍ := freeLinear R.val
  have hf := actual_reference_native_finite_area R l
  have hn : cuspNumber (linearGroup R.val) = n := actual_cuspClass_card R.val l P
  let Δ := linearGroup R.val
  let A := AddedCenters Δ
  let E : OrbitSurface Δ ≃ₜ ↥(Aᶜ) :=
    (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      unfold A
      rw [addedCenters_eq_compl_old, compl_compl]))
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  have ha : A.Finite := finite_range _
  have hc : A.ncard = n := by
    have hi : Function.Injective (newPoint Δ) := fun _ _ h => Sum.inr.inj h
    exact (Set.ncard_range_of_injective hi).trans hn
  have hu : FiniteBetti (OrbitSurface Δ) := RationalActualCoreEuler.orbit_finite Δ hf
  have hx := (fill_points ha (hu.move E)).2
  rwa [← singularEuler_homeomorph E, hc] at hx

theorem image_euler : singularEuler (CompleteSurface G₀) =
    singularEuler (CompleteSurface R.val) := by
  let m := completeMarking ρ
  let Γ : CofiniteSurfaceGroup := ⟨G₀, m.property.cofinite⟩
  let l := classicalLift (Deck R.val) R.val.property.2
  let k := classicalLift (Deck G₀) (G₀).property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let : DiscreteTopology k.group := discreteLinear G₀
  let : IsCancelSMul k.group ℍ := freeLinear G₀
  obtain ⟨G, _, hG⟩ := m.property.marking
  let E := l.equivalence.trans ((markedImageDeckEquiv m).trans k.equivalence.symm)
  have hE (a : l.group) (z : ℍ) : G (a • z) = E a • G z := by
    change G ((a : SL(2, ℝ)) • z) = (E a : SL(2, ℝ)) • G z
    rw [← lift_action (Deck R.val) l a, hG, ← lift_action (Deck Γ.val) k (E a)]
    have he : k.equivalence (E a) = markedImageDeckEquiv m (l.equivalence a) :=
      k.equivalence.apply_symm_apply _
    rw [he]
    rfl
  let H := originalSLOrbitHomeomorph l.group k.group G E hE
  exact (cap_euler Γ (markedImagePeripheral m)).trans
    ((congrArg (· + (n : ℤ)) (singularEuler_homeomorph H).symm).trans (cap_euler R P).symm)

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
