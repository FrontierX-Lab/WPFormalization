import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorModuli

/-! Complex reflection on genus zero curves with all labels and stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing.Mirror
namespace Sphere

variable {n : ℕ} (hr : 2 < 2 * 0 + n)
local notation "P₁" => actualWPPeripheral 0 n hr
local notation "R₁" => actualWPReference 0 n hr
local notation "Raw" => MarkedRepresentation P₁ 0
local notation "Word" => Deck (Subtype.val R₁)
local notation "C₁" => actualBorderedInversePrecompositionAction P₁ 0
  (actualGeometricMarkingGroup P₁)

theorem reflected_identification
    (e : MulAut (Deck (R₁).val)) (κ : Raw → Raw)
    (hi : Function.Involutive e)
    (he : ∀ j, IsConj ((P₁).generator j) (e ((P₁).generator j)) ∨
      IsConj ((P₁).generator j)⁻¹ (e ((P₁).generator j)))
    (hk : ∀ (u : Raw) (a : Word), (κ u).val.hom a = reflectingPSL (u.val.hom (e a))) :
    ∃ J : Physical.Identification 0 (C₁),
      ∀ (Y : Physical.Object 0 n) (h : Smooth Y.prestable.projection) (u : Raw),
        UniformizedBy hr Y u → J.proj Y h = toModuli (κ u) := by
  let hu := genusZero_uniformizes hr
  let F := fun (Y : Physical.Object 0 n) (h : Smooth Y.prestable.projection) =>
    toModuli (κ (hu Y).choose)
  have hF (Y : Physical.Object 0 n) (h : Smooth Y.prestable.projection) (u : Raw)
      (hy : UniformizedBy hr Y u) : F Y h = toModuli (κ u) :=
    descends P₁ e κ he hk _ _ (UniformizedBy.unique hr _ u (hu Y).choose_spec hy)
  refine ⟨⟨F, ?_, ?_⟩, hF⟩
  · intro Y Z h k
    rw [← (genusZero_moduli hr).classify Y Z h k]
    change toModuli (κ (hu Y).choose) = toModuli (κ (hu Z).choose) ↔
      toModuli (hu Y).choose = toModuli (hu Z).choose
    refine ⟨fun ha => ?_, descends P₁ e κ he hk _ _⟩
    have ha' := descends P₁ e κ he hk _ _ ha
    rwa [twice P₁ e κ hi hk _, twice P₁ e κ hi hk _] at ha'
  intro x
  induction x using Quot.inductionOn with
  | h r =>
    obtain ⟨Y, hY, hy⟩ := genusZero_algebraizes hr (κ r)
    refine ⟨Y, hY, (hF Y hY _ hy).trans (congrArg toModuli (twice P₁ e κ hi hk r)), ?_⟩
    have hS := genusZero_stabilizer hr r (C₁)
    let _ := genusZero_pointed_subsingleton hr (C := Y) (C' := Y)
    refine ⟨⟨fun _ => 𝟙 Y, fun _ => 1, ?_, ?_⟩⟩
    · exact fun x => @Subsingleton.elim _ hS _ x
    intro f
    exact (genusZero_pointedEquiv hr).injective (Subsingleton.elim _ _)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
