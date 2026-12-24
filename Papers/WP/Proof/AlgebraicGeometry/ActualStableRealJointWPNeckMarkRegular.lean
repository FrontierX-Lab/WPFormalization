import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkTracked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceMarking

/-! Changing a marking equivariantly preserves the developed representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric AlgebraicGeometry CategoryTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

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

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



local notation "Ref" => CompleteSurface R.val
local notation "p₀" => referenceProjection R

def Along (D : Ref ≃ₜ M) : Prop :=
  (∀ i, E (referenceCentre P i) = D (referenceCentre P i)) ∧
  ∃ L : ℍ ≃ₜ ℍ, (∀ z, D (p₀ (L z)) = E (p₀ z)) ∧
    ∀ (d : Word) z, L ((d : PSL2) • z) = (d : PSL2) • L z

theorem along_self : Along P E E :=
  ⟨fun _ => rfl,Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem along_step {D D' : Ref ≃ₜ M} (J : M ≃ₜ M)
    (h : Along P D E) (h' : Along P D' (D.trans J)) : Along P D' (E.trans J) := by
  obtain ⟨a,L,hl,he⟩ := h
  obtain ⟨b,L',hl',he'⟩ := h'
  refine ⟨fun i => (b i).trans (congrArg J (a i)),L'.trans L,?_,?_⟩
  · intro z
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,hl]
    exact hl' z
  intro d z
  simp only [Homeomorph.trans_apply,he,he']

variable [ChartedSpace ℂ M]

def Regularized : Prop :=
  ∃ D : Ref ≃ₜ M, Along P E D ∧ ∀ i, PositiveGerm D (referenceCentre P i)

theorem tracked_along {D : Ref ≃ₜ M} {u : Raw} (h : Along P E D) (hu : Tracked P D u) :
    Tracked P E u := by
  obtain ⟨_,L,hl,he⟩ := h
  obtain ⟨K,H,ha,hb⟩ := hu
  refine ⟨K,L.trans H,fun d z => ?_,fun z => ?_⟩
  · simp only [Homeomorph.trans_apply,he,ha]
  rw [← hl]
  exact hb _

variable [IsManifold 𝓘(ℂ) ∞ M]

theorem develop_track (j : Fin n) (h : ∀ i, PositiveGerm E (referenceCentre P i)) :
    ∃ (u : Raw) (H : ℍ ≃ₜ ℍ), (∀ (d : Word) z, H ((d : PSL2) • z) = u.val.hom d • H z) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ p₀) ∘ H.symm) ∧ Tracked P E u := by
  obtain ⟨ρ,H,he,ho,hf,hu⟩ := signed_marking P (h j) (fun i => Or.inl (h i))
  have hc := marked_ends P H hu
  let u : Raw := ⟨ρ,(actual_zero_mixedAdmissible_iff P ρ).mpr (admissible P ρ H he ho hc)⟩
  obtain ⟨K,_,hK⟩ := projected_filling u E H he hc hf
  exact ⟨u,H,he,hf,K,H,he,hK⟩

theorem regularized_track (j : Fin n) (h : Regularized P E) :
    ∃ u : Raw, Tracked P E u := by
  obtain ⟨D,hD,hp⟩ := h
  obtain ⟨u,_,_,_,hu⟩ := develop_track P D j hp
  exact ⟨u,tracked_along P E hD hu⟩

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
