import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCovering

/-! A lift fixing a prescribed ordinary basepoint of a marked homeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.Joint
variable {M : Type} [TopologicalSpace M] {n : ℕ} {G : CofiniteSurfaceGroup}
    (P : PeripheralSystem G.val n)
local notation "L₀" => classicalLift (Deck G.val) (And.right (Subtype.property G.val))
local notation "Δ₀" => linearGroup G.val
local notation "π₀" => OrbitSurface.projection Δ₀

theorem marked_forward (E : CompleteSurface G.val ≃ₜ M) (J : M ≃ₜ M)
    (he : ∀ i, J (E (referenceCentre P i)) = E (referenceCentre P i))
    (z₀ : ℍ) (hz : J (E (referenceProjection G z₀)) = E (referenceProjection G z₀)) :
    ∃ j : C(ℍ, ℍ), j z₀ = z₀ ∧
      ∀ z, E (referenceProjection G (j z)) = J (E (referenceProjection G z)) := by
  let p := E ∘ referenceProjection G
  have hp : Continuous p := E.continuous.comp (projection_local G).continuous
  have h (z : ℍ) : J (p z) ∈ range p := by
    apply (reference_range P E _).mp
    intro i hi
    have hc := (reference_range P E (p z)).mpr ⟨z, rfl⟩ i
    exact hc (J.injective (hi.trans (he i).symm))
  let f : C(ℍ, range p) := ⟨fun z => ⟨J (p z), h z⟩, (J.continuous.comp hp).subtype_mk _⟩
  have hf : rangeFactorization p z₀ = f z₀ := Subtype.ext hz.symm
  obtain ⟨j, ⟨hj, hk⟩, _⟩ := (reference_cover G E).existsUnique_continuousMap_lifts f z₀ z₀ hf
  exact ⟨j, hj, fun z => congrArg Subtype.val (congrFun hk z)⟩

theorem marked_lift (E : CompleteSurface G.val ≃ₜ M) (J : M ≃ₜ M)
    (he : ∀ i, J (E (referenceCentre P i)) = E (referenceCentre P i))
    (z₀ : ℍ) (hz : J (E (referenceProjection G z₀)) = E (referenceProjection G z₀)) :
    ∃ j : ℍ ≃ₜ ℍ, j z₀ = z₀ ∧
      ∀ z, E (referenceProjection G (j z)) = J (E (referenceProjection G z)) := by
  obtain ⟨j, hj, h₁⟩ := marked_forward P E J he z₀ hz
  obtain ⟨k, hk, h₂⟩ := marked_forward P E J.symm
    (fun i => J.symm_apply_eq.mpr (he i).symm) z₀ (J.symm_apply_eq.mpr hz.symm)
  have hu (f g : C(ℍ, ℍ)) (hf : f z₀ = z₀) (hg : g z₀ = z₀)
      (hh : ∀ z, E (referenceProjection G (f (g z))) = E (referenceProjection G z)) :
      Function.LeftInverse f g := by
    have hc : f ∘ g = id := by
      refine (reference_cover G E).eq_of_comp_eq (f.continuous.comp g.continuous)
        continuous_id ?_ z₀ ?_
      · funext z
        exact Subtype.ext (hh z)
      · exact (congrArg f hg).trans hf
    exact fun z => congrFun hc z
  have hkj := hu k j hk hj (fun z => by rw [h₂, h₁, J.symm_apply_apply])
  have hjk := hu j k hj hk (fun z => by rw [h₁, h₂, J.apply_symm_apply])
  exact ⟨⟨⟨j, k, hkj, hjk⟩, j.continuous, k.continuous⟩, hj, h₁⟩

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
