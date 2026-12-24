import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianHomotopy

/-! A lift on one closed side acts on its stabilizer by the endpoint conjugation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

variable {a : PSLAxis R.val}

theorem deck_transport (j : ℍ ≃ₜ ℍ) {z₀ : ℍ} (hw : ∀ (w : Word) z,
    p (j ((w : PSL2) • z)) = p (j z)) (d w : Word)
    (he : (d : PSL2) • j ((w : PSL2) • z₀) = (w : PSL2) • (d : PSL2) • j z₀)
    (x : ℍ) :
    j ((w : PSL2) • x) = ((d⁻¹ * w * d : Word) : PSL2) • j x := by
  let W := ((d⁻¹ * w * d : Word) : PSL2)
  refine congrFun ((reference_cover R E).eq_of_comp_eq
    (j.continuous.comp (isometry_smul ℍ (w : PSL2)).continuous)
    ((isometry_smul ℍ W).continuous.comp j.continuous) ?_ z₀ ?_) x
  · funext z
    apply Subtype.ext
    change p (j ((w : PSL2) • z)) = E (referenceProjection R (((d⁻¹*w*d : Word) : PSL2) • j z))
    rw [hw,projection_deck]
    rfl
  · change j ((w : PSL2) • z₀) = ((d⁻¹ * w * d : Word) : PSL2) • j z₀
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,mul_smul,
      eq_inv_smul_iff]
    exact he

theorem side_transport (c : CutComponent a) (z₀ : ℍ) (hz : z₀ ∈ frontier (componentRegion a c))
    (B : I × ℍ → M) (hc : Continuous B)
    (hu : ∀ t z, z ∈ closure (componentRegion a c) → B (t, z) ∈ range p)
    (j : ℍ ≃ₜ ℍ) (h0 : ∀ z, B (0, z) = p z) (h1 : ∀ z, B (1, z) = p (j z))
    (hj : j z₀ = z₀) (q : C(I, ℍ)) (hq : ∀ t, p (q t) = B (t, z₀)) (hq0 : q 0 = z₀)
    (d : Word) (hd : q 1 = (d : PSL2) • z₀)
    (he : ∀ t (w : Word) z, B (t, (w : PSL2) • z) = B (t, z)) :
    ∀ w ∈ componentStabilizer a c, ∀ x : ℍ,
      j ((w : PSL2) • x) = ((d⁻¹ * w * d : Word) : PSL2) • j x := by
  intro w hw
  have hsm : (w : PSL2) • z₀ ∈ closure (componentRegion a c) := by
    have him : (fun z : ℍ => (w : PSL2) • z) '' componentRegion a c = componentRegion a c := hw
    have hl := image_closure_subset_closure_image (isometry_smul ℍ (w : PSL2)).continuous
      (s := componentRegion a c) (mem_image_of_mem _ hz.1)
    exact him ▸ hl
  have h := endpoint_transport E _ (side_connected c).closure B hc hu j
    (fun z _ => h0 z) (fun z _ => h1 z) _ hz.1 hj q hq hq0 d hd w hsm
    (fun t => he t w z₀)
  exact deck_transport E j (fun m z => by rw [← h1,he,h1]) d w h

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
