import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkRegular

/-! Holomorphic germs move along a continuous marking by local supported slides. -/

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

variable (G : ℝ → CompleteSurface R.val ≃ₜ M)
    (hg : Continuous fun q : ℝ × CompleteSurface R.val => G q.1 q.2)

include hg in
theorem slide {U : Set ℝ} (hU : Convex ℝ U) (t : ℝ) (ht : t ∈ U)
    (B : ℝ → M ≃ₜ M) (hb : Continuous fun q : ℝ × M => B q.1 q.2)
    (h₀ : ∀ z, B t z = z)
    (h : ∀ s ∈ U, ∀ i, B s (G s (referenceCentre P i)) = G t (referenceCentre P i))
    (s : ℝ) (hs : s ∈ U) : Along P (G t) ((G s).trans (B s)) := by
  let r : I → ℝ := fun a => (1-a.val) • s + a.val • t
  have h₁ : r 1 = t := by simp [r]
  have h₂ : r 0 = s := by simp [r]
  have hr : Continuous r := by unfold r; fun_prop
  have hu (a : I) : r a ∈ U :=
    hU hs ht (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel _ _)
  let f : I × ℍ → M := fun q => B (r q.1) (G (r q.1) (p₀ q.2))
  have hf : Continuous f := hb.comp ((hr.comp continuous_fst).prodMk
    (hg.comp ((hr.comp continuous_fst).prodMk ((projection_local R).continuous.comp
      continuous_snd))))
  refine ⟨fun i => (h _ hs i).symm,align P ((G s).trans (B s)) (G t) (h _ hs) f hf
    (fun z => ?_) (fun z => ?_) (fun a w z => ?_) (fun a z i => ?_)⟩
  · simp only [f,h₂,Homeomorph.trans_apply]
  · simp only [f,h₁,h₀]
  · simp only [f,projection_deck]
  intro he
  have he' := (he.trans (h _ hs i)).trans (h _ (hu a) i).symm
  have he'' := (G (r a)).injective ((B (r a)).injective he')
  exact (reference_range P (G t) _).mpr ⟨z,rfl⟩ i (congrArg (G t) he'')

variable [ChartedSpace ℂ M]

theorem regularized_step (D : Ref ≃ₜ M) (h : Regularized P E) (J : M ≃ₜ M)
    (hj : ∀ i, PositiveGerm J (E (referenceCentre P i)))
    (ha : Along P D (E.trans J)) : Regularized P D := by
  obtain ⟨K,hk,hs⟩ := h
  refine ⟨K.trans J,along_step P K J hk ha,fun i => ?_⟩
  have ht := hj i
  rw [hk.1 i] at ht
  filter_upwards [hs i,K.continuous.continuousAt.eventually ht] with z hz hz'
  exact hz'.comp z hz

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
