import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanOrientedShores
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedSingletonShoreTransport

/-! A noncentral word in the left chamber cannot straighten to the opposite shore. -/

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

open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial Uniqueness
open Physical.Holonomy.Goldman.Periods

variable {Γ Λ : SurfaceGroup} {a : PSLAxis Γ} {b : PSLAxis Λ} (A : CutSides a) (B : CutSides b)
local notation "c₀" => (fun _ : Fin 1 => a)
local notation "c₁" => (fun _ : Fin 1 => b)

theorem wall_translate_closed {x : CutComponent a}
    (hf : axisWall a ⊆ frontier (componentRegion a x))
    (d : Deck Γ) (hd : d ∈ componentStabilizer a x) :
    (d : PSL2) • a.axis 0 ∈ closure (componentRegion a x) := by
  have ht := frontier_subset_closure (hf (show a.axis 0 ∈ axisWall a from ⟨0,rfl⟩))
  have h := image_closure_subset_closure_image
    (isometry_smul ℍ (d : PSL2)).continuous (mem_image_of_mem _ ht)
  have he : d • componentRegion a x = componentRegion a x := hd
  change _ ∈ closure (d • componentRegion a x) at h
  rwa [he] at h

theorem no_interchange (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Λ ∘ b.axis) (Ico 0 b.period)) (f : Deck Γ ≃* Deck Λ)
    (hf : b.deck = f a.deck) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (d : Deck Γ) (hd : d ∈ componentStabilizer a A.left) (hn : ¬ Commute a.deck d)
    (he : f d ∈ componentStabilizer b B.right) : False := by
  have hsa : CutTree.IsSimpleCut Γ (c₀) :=
    ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hsb : CutTree.IsSimpleCut Λ (c₁) :=
    ⟨fun _ => hb,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have h₀ : (CutTree.orderedLiftedWall Γ (c₀) 0 1).val = axisWall a := by
    simp only [CutTree.orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall]
  have h₁ : (CutTree.orderedLiftedWall Λ (c₁) 0 (f 1)).val = axisWall b := by
    simp only [map_one,CutTree.orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall]
  have hne : CutTree.orderedLiftedWall Γ (c₀) 0 1 ≠ CutTree.orderedLiftedWall Γ (c₀) 0 d := by
    intro h
    have hw : d ∈ wallStabilizer a := (congrArg Subtype.val h).symm.trans h₀
    rw [A.edgeCyclic] at hw
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact hn (Commute.refl _ |>.zpow_right _)
  have hs := CutTree.original_transported_wall_physical_shore Γ Λ (c₀) (c₁) hsa hsb f
    (fun _ => hf) F hF hAct 0 0 1 d hne A.normalization B.normalization
    (h₀.trans (congrArg range (funext A.normalizedAxis)))
    (h₁.trans (congrArg range (funext B.normalizedAxis)))
    (by simpa using Shore.normalized_translates A) (by simpa using Shore.normalized_translates B)
    ((d : PSL2) • a.axis 0) ⟨_,mem_range_self 0,rfl⟩
    ((f d : PSL2) • b.axis 0) ⟨_,mem_range_self 0,rfl⟩
  have hL : closure (componentRegion a A.left) ⊆ {x : ℍ | (A.normalization⁻¹ • x).re ≤ 0} := by
    apply closure_minimal _
      (isClosed_le (UpperHalfPlane.continuous_re.comp (continuous_const_smul _)) continuous_const)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := A.leftSide hx
    simp only [mem_ofPred_eq,comp_apply,inv_smul_smul]
    exact le_of_lt (show _ < _ from hz)
  have hR : closure (componentRegion b B.right) ⊆ {x : ℍ | 0 ≤ (B.normalization⁻¹ • x).re} := by
    apply closure_minimal _
      (isClosed_le continuous_const (UpperHalfPlane.continuous_re.comp (continuous_const_smul _)))
    intro x hx
    obtain ⟨z,hz,rfl⟩ := B.rightSide hx
    simp only [mem_ofPred_eq,comp_apply,inv_smul_smul]
    exact le_of_lt (show _ < _ from hz)
  exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (hL (wall_translate_closed A.leftFrontier d hd))
    (hR (wall_translate_closed B.rightFrontier (f d) he)))

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
