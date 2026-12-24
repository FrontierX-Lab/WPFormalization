import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskDirection

/-! Transport the stabilizer using a homotopy only on the closure of its own side. -/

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


variable (J : M ≃ₜ M) (j : ℍ ≃ₜ ℍ)
    (hj : ∀ z, E (referenceProjection R (j z)) = J (E (referenceProjection R z)))
    (hj0 : j (a.axis 0) = a.axis 0)

omit [T2Space M] in
include hj hj0 in
theorem restricted_transport (c : CutComponent a)
    (hcl : axisWall a ⊆ frontier (componentRegion a c))
    (B : I × M → M) (hc : Continuous B)
    (hu : ∀ t z, z ∈ closure (componentRegion a c) → B (t, p z) ∈ range p)
    (h0 : ∀ z ∈ closure (componentRegion a c), B (0, p z) = p z)
    (h1 : ∀ z ∈ closure (componentRegion a c), B (1, p z) = J (p z))
    (q : C(I, ℍ)) (hq : ∀ t, p (q t) = B (t, p (a.axis 0))) (hq0 : q 0 = a.axis 0)
    (d : Word) (hd : q 1 = (d : PSL2) • a.axis 0) :
    ∀ w ∈ componentStabilizer a c, ∀ x : ℍ,
      j ((w : PSL2) • x) = ((d⁻¹ * w * d : Word) : PSL2) • j x := by
  intro w hw
  have hz := hcl ⟨0,rfl⟩
  have hsm : (w : PSL2) • a.axis 0 ∈ closure (componentRegion a c) := by
    have him : (fun z : ℍ => (w : PSL2) • z) '' componentRegion a c = componentRegion a c := hw
    have hl := image_closure_subset_closure_image (isometry_smul ℍ (w : PSL2)).continuous
      (s := componentRegion a c) (mem_image_of_mem _ hz.1)
    exact him ▸ hl
  have hv : Continuous p := E.continuous.comp (projection_local R).continuous
  have h := endpoint_transport E _ (side_connected c).closure (fun u => B (u.1,p u.2))
    (hc.comp (continuous_fst.prodMk (hv.comp continuous_snd))) hu j h0
    (fun z hz => (h1 z hz).trans (hj z).symm) _ hz.1 hj0 q hq hq0 d hd w hsm
    (fun _ => by dsimp only [Function.comp_apply]; rw [projection_deck])
  exact deck_transport E j (fun m z => by
    dsimp only [Function.comp_apply]
    rw [hj,hj,projection_deck]) d w h

omit [T2Space M] in
include hφ hj hj0 in
theorem outside_fixed (c : CutComponent a)
    (hcl : axisWall a ⊆ frontier (componentRegion a c))
    (ho : ∀ z ∈ componentRegion a c, p z ∉ B₀)
    (hJ : ∀ z ∉ A₀, J z = z) :
    ∀ w ∈ componentStabilizer a c, ∀ x : ℍ, j ((w : PSL2) • x) = (w : PSL2) • j x := by
  have hv : Continuous p := E.continuous.comp (projection_local R).continuous
  have ht : closure (componentRegion a c) ⊆ p ⁻¹' (A₀)ᶜ :=
    closure_minimal (fun z hz h => ho z hz (image_mono ball_subset_closedBall h))
      ((hφ.isOpenMap _ isOpen_ball).isClosed_compl.preimage hv)
  have h := restricted_transport E J j hj hj0 c hcl Prod.snd continuous_snd
    (fun _ z _ => mem_range_self _) (fun _ _ => rfl) (fun z hz => (hJ _ (ht hz)).symm)
    (ContinuousMap.const _ (a.axis 0)) (fun _ => rfl) rfl 1 (by simp)
  simpa using h

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
