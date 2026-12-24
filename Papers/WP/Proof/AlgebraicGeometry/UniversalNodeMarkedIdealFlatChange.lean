import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdealDual
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Flat extension of the actual ideal of the original nodal section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance flatIdealOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

variable (S : Type*) [CommRing S] [Algebra (A u v) S]

/-- The actual marked ideal extended to the new affine nodal neighbourhood. -/
abbrev extendedMarkedNodeIdeal := (MarkedNodeIdeal u v).map (algebraMap (A u v) S)

private def intoScalarRing : S ⊗[A u v] MarkedNodeIdeal u v →ₗ[S] S :=
  (AlgebraTensorModule.rid (A u v) S S).toLinearMap.comp
    (AlgebraTensorModule.lTensor S S (MarkedNodeIdeal u v).subtype)

private theorem intoScalarRing_tmul (s : S) (z : MarkedNodeIdeal u v) :
    intoScalarRing u v S (s ⊗ₜ[A u v] z) = algebraMap (A u v) S z.val * s := by
  change z.val • s = _
  exact Algebra.smul_def z.val s

private theorem intoScalarRing_range :
    LinearMap.range (intoScalarRing u v S) = (extendedMarkedNodeIdeal u v S : Submodule S S) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul s z =>
      rw [intoScalarRing_tmul, mul_comm]
      exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem (algebraMap (A u v) S) z.property)
    | add z t hz ht => rw [map_add]; exact Submodule.add_mem _ hz ht
  · have hMark : MarkedNodeIdeal u v = Ideal.span {firstMarkEquation u v, secondMarkEquation u v} := markIdeal_eq u v
    have hMapped : (MarkedNodeIdeal u v).map (algebraMap (A u v) S) =
        Ideal.span {algebraMap (A u v) S (firstMarkEquation u v), algebraMap (A u v) S (secondMarkEquation u v)} := by
      rw [hMark, Ideal.map_span, Set.image_pair]
    change ((MarkedNodeIdeal u v).map (algebraMap (A u v) S) : Submodule S S) ≤ _
    rw [hMapped]
    apply Ideal.span_le.mpr
    intro s hs
    rcases hs with hs | hs
    · rw [hs]
      exact ⟨1 ⊗ₜ[A u v] firstMarkGenerator u v, by rw [intoScalarRing_tmul, mul_one]; rfl⟩
    · rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact ⟨1 ⊗ₜ[A u v] secondMarkGenerator u v, by rw [intoScalarRing_tmul, mul_one]; rfl⟩

/-- The actual extension of the marked ideal is its scalar extension along a flat ring map. -/
def markedNodeIdealFlatExtensionEquiv [Module.Flat (A u v) S] :
    S ⊗[A u v] MarkedNodeIdeal u v ≃ₗ[S] extendedMarkedNodeIdeal u v S := by
  have hInj : Function.Injective (AlgebraTensorModule.lTensor S S (MarkedNodeIdeal u v).subtype) := by
    change Function.Injective ((MarkedNodeIdeal u v).subtype.lTensor S)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (MarkedNodeIdeal u v).injective_subtype
  have hi : Function.Injective (intoScalarRing u v S) :=
    (AlgebraTensorModule.rid (A u v) S S).injective.comp hInj
  exact (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ (intoScalarRing_range u v S))

/-- Evaluating the exact extension on a pure tensor is the original scalar extension formula. -/
theorem markedNodeIdealFlatExtensionEquiv_tmul [Module.Flat (A u v) S] (s : S) (z : MarkedNodeIdeal u v) :
    ((markedNodeIdealFlatExtensionEquiv u v S) (s ⊗ₜ[A u v] z) : S) = algebraMap (A u v) S z.val * s :=
  intoScalarRing_tmul u v S s z

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
