import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianRead

/-! The ordinary endpoint of a deck-invariant homotopy lifts equivariantly. -/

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

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0


theorem endpoint_equivariant
    (B : I × ℍ → M) (hc : Continuous B) (h0 : ∀ z, B (0, z) = p z)
    (hd : ∀ t (w : Word) z, B (t, (w : PSL2) • z) = B (t, z))
    (ha : ∀ t z i, B (t, z) ≠ E (referenceCentre P i)) :
    ∃ F : C(ℍ, ℍ), (∀ z, p (F z) = B (1, z)) ∧
      ∀ (w : Word) z, F ((w : PSL2) • z) = (w : PSL2) • F z := by
  let C := reference_cover R E
  have hs (x : I × ℍ) : B x ∈ range p := (reference_range P E _).mp (ha x.1 x.2)
  let b : C(I × ℍ, range p) := ⟨fun x => ⟨B x, hs x⟩, hc.subtype_mk _⟩
  let i := ContinuousMap.id ℍ
  have hb (z : ℍ) : b (0, z) = rangeFactorization p (i z) := Subtype.ext (h0 z)
  let L := C.liftHomotopy b i hb
  have hl (t : I) (z : ℍ) : p (L (t, z)) = B (t, z) :=
    congrArg Subtype.val (congrFun (C.liftHomotopy_lifts b i hb) (t, z))
  have hx (z) : L (0, z) = z := C.liftHomotopy_zero b i hb z
  refine ⟨⟨fun z => L (1, z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    hl 1, ?_⟩
  intro w z
  have he : (fun t : I => L (t, (w : PSL2) • z)) = fun t => (w : PSL2) • L (t, z) := by
    refine C.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((isometry_smul ℍ (w : PSL2)).continuous.comp
        (L.continuous.comp (continuous_id.prodMk continuous_const))) ?_ 0 ?_
    · funext t
      apply Subtype.ext
      change p (L (t, (w : PSL2) • z)) = E (referenceProjection R ((w : PSL2) • L (t, z)))
      rw [hl, projection_deck]
      exact (hd t w z).trans (hl t z).symm
    · rw [hx, hx]
  exact congrFun he 1

theorem endpoint_inverse (E' : CompleteSurface R.val ≃ₜ M)
    (h : ∀ i, E (referenceCentre P i) = E' (referenceCentre P i))
    (F : C(ℍ, ℍ)) (hf : ∀ z, p (F z) = E' (referenceProjection R z)) :
    ∃ l : ℍ ≃ₜ ℍ, ∀ z, l z = F z := by
  let q := E' ∘ referenceProjection R
  have hp : Continuous p := E.continuous.comp (projection_local R).continuous
  have hs (z : ℍ) : p z ∈ range q := by
    apply (reference_range P E' _).mp
    intro i hi
    exact (reference_range P E _).mpr ⟨z, rfl⟩ i (hi.trans (h i).symm)
  let b : C(ℍ, range q) := ⟨fun z => ⟨p z, hs z⟩, hp.subtype_mk _⟩
  let x := UpperHalfPlane.I
  have hx : rangeFactorization q x = b (F x) := Subtype.ext (hf x).symm
  obtain ⟨G, ⟨hg, hh⟩, _⟩ := (reference_cover R E').existsUnique_continuousMap_lifts
    b (F x) x hx
  have he (z) : q (G z) = p z := congrArg Subtype.val (congrFun hh z)
  have hf' (z) : p (F z) = q z := hf z
  have h₁ : G ∘ F = id := by
    refine (reference_cover R E').eq_of_comp_eq (G.continuous.comp F.continuous)
      continuous_id ?_ x hg
    exact funext fun z => Subtype.ext ((he _).trans (hf' z))
  have h₂ : F ∘ G = id := by
    refine (reference_cover R E).eq_of_comp_eq (F.continuous.comp G.continuous)
      continuous_id ?_ (F x) (congrArg F hg)
    exact funext fun z => Subtype.ext ((hf' _).trans (he z))
  exact ⟨⟨⟨F, G, fun z => congrFun h₁ z, fun z => congrFun h₂ z⟩,
    F.continuous, G.continuous⟩, fun _ => rfl⟩

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
