import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusMarkLift

/-! Lift a marked homeomorphism between two different finite area surfaces. -/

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

variable {G' : CofiniteSurfaceGroup} (P' : PeripheralSystem G'.val n)
  (E : CompleteSurface G.val ≃ₜ M) (E' : CompleteSurface G'.val ≃ₜ M)
  (he : ∀ i, E (referenceCentre P i) = E' (referenceCentre P' i))
  (z₀ z₁ : ℍ) (hz : E (referenceProjection G z₀) = E' (referenceProjection G' z₁))

include he hz

theorem forward_between :
    ∃ j : C(ℍ, ℍ), j z₀ = z₁ ∧
      ∀ z, E' (referenceProjection G' (j z)) = E (referenceProjection G z) := by
  let q := E ∘ referenceProjection G
  let p := E' ∘ referenceProjection G'
  have hq : Continuous q := E.continuous.comp (projection_local G).continuous
  have hu (z : ℍ) : q z ∈ range p := by
    apply (reference_range P' E' _).mp
    intro i hi
    exact (reference_range P E (q z)).mpr ⟨z,rfl⟩ i (hi.trans (he i).symm)
  let f : C(ℍ, range p) := ⟨fun z => ⟨q z,hu z⟩,hq.subtype_mk _⟩
  have hf : rangeFactorization p z₁ = f z₀ := Subtype.ext hz.symm
  obtain ⟨j,⟨hj,hk⟩,_⟩ := (reference_cover G' E').existsUnique_continuousMap_lifts f z₀ z₁ hf
  exact ⟨j,hj,fun z => congrArg Subtype.val (congrFun hk z)⟩

theorem lift_between :
    ∃ j : ℍ ≃ₜ ℍ, j z₀ = z₁ ∧
      ∀ z, E' (referenceProjection G' (j z)) = E (referenceProjection G z) := by
  obtain ⟨j,hj,h₁⟩ := forward_between P P' E E' he z₀ z₁ hz
  obtain ⟨k,hk,h₂⟩ := forward_between P' P E' E (fun i => (he i).symm) z₁ z₀ hz.symm
  have hu (R : CofiniteSurfaceGroup) (A : CompleteSurface R.val ≃ₜ M)
      (f g : C(ℍ, ℍ)) (a b : ℍ) (hf : f b = a) (hg : g a = b)
      (hh : ∀ z, A (referenceProjection R (f (g z))) = A (referenceProjection R z)) :
      Function.LeftInverse f g := by
    have hc : f ∘ g = id := by
      refine (reference_cover R A).eq_of_comp_eq (f.continuous.comp g.continuous)
        continuous_id ?_ a ?_
      · funext z
        exact Subtype.ext (hh z)
      · exact (congrArg f hg).trans hf
    exact fun z => congrFun hc z
  have hkj := hu G E k j z₀ z₁ hk hj (fun z => by rw [h₂,h₁])
  have hjk := hu G' E' j k z₁ z₀ hj hk (fun z => by rw [h₁,h₂])
  exact ⟨⟨⟨j,k,hkj,hjk⟩,j.continuous,k.continuous⟩,hj,h₁⟩

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
