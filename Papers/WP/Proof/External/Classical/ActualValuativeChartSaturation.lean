import Papers.WP.Proof.External.Classical.ActualProperValuationCenter

/-! A local certificate that an additive subgroup of a chart ring contains one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable {R A : Type} [CommRing R] [Field A]

def multipliers (D : AddSubgroup A) : Subring A where
  carrier := {a | ∀ z ∈ D, a * z ∈ D}
  zero_mem' z _ := by rw [zero_mul]; exact D.zero_mem
  add_mem' ha hb z hz := by rw [add_mul]; exact D.add_mem (ha z hz) (hb z hz)
  neg_mem' ha z hz := by rw [neg_mul]; exact D.neg_mem (ha z hz)
  one_mem' z hz := by rwa [one_mul]
  mul_mem' ha hb z hz := by rw [mul_assoc]; exact ha _ (hb z hz)

def multiplierIdeal (D : AddSubgroup A) : Ideal (multipliers D) where
  carrier := {a | a.val ∈ D}
  zero_mem' := D.zero_mem
  add_mem' := fun h k => D.add_mem h k
  smul_mem' := fun a b hb => a.property b.val hb

def StableAt (D : AddSubgroup R) (s : R) : Prop := ∀ z ∈ D, s * z ∈ D

theorem stable_multiplier (f : R →+* A) {D : AddSubgroup R} {s : R} (h : StableAt D s) :
    f s ∈ multipliers (D.map f.toAddMonoidHom) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨s * x, h x hx, map_mul f s x⟩

theorem proper_saturation [IsIntegral W] [IsProper q] [Nonempty U]
    (D : AddSubgroup Γ(W, U))
    (hc : ∀ a : K, StableAt D (affineGroundConstants q U a))
    (hl : ∀ x : W, ∃ (V : W.Opens) (_ : x ∈ V) (_ : Nonempty V)
      (s : Γ(W, U)) (r : Γ(W, V)) (k : ℕ), StableAt D s ∧ s ^ k ∈ D ∧
        W.germToFunctionField U s * W.germToFunctionField V r = 1) :
    (1 : Γ(W, U)) ∈ D := by
  let f := (W.germToFunctionField U).hom
  let E := D.map f.toAddMonoidHom
  let I := multiplierIdeal E
  by_contra h
  have hn : I ≠ ⊤ := by
    intro e
    have hx : (1 : multipliers E) ∈ I := e.symm ▸ Submodule.mem_top
    obtain ⟨x, hx, he⟩ := (show (1 : W.functionField) ∈ E from hx)
    have h₁ : x = 1 := W.germToFunctionField_injective U
      (show f x = f 1 from he.trans (map_one f).symm)
    exact h (h₁ ▸ hx)
  obtain ⟨B, hB, hJ⟩ := I.image_subset_nonunits_valuationSubring hn
  have hK (a : K) : Spec.preimage (W.fromSpecStalk (genericPoint W) ≫ q) a ∈ B := by
    rw [← generic_preimage q U]
    exact hB (stable_multiplier f (hc a))
  obtain ⟨x, hx⟩ := proper_center q B hK
  obtain ⟨V, hv, hV, s, r, k, hs, hk, he⟩ := hl x
  let a : multipliers E := ⟨f s, stable_multiplier f hs⟩
  have hi : a ^ k ∈ I :=
    (show (f s) ^ k ∈ E from ⟨s ^ k, hk, map_pow f s k⟩)
  have hu : (f s) ^ k ∈ B.nonunits := hJ ⟨a ^ k, hi, rfl⟩
  have hw : (f s) ^ k * (W.germToFunctionField V r) ^ k = 1 := by
    rw [← mul_pow, show f s * _ = 1 from he, one_pow]
  rcases B.mem_nonunits_iff_or.mp hu with hz | hz
  · rw [hz, zero_mul] at hw
    exact zero_ne_one hw
  · apply hz
    rw [inv_eq_of_mul_eq_one_right hw]
    exact B.pow_mem (hx V hv r) k

end GradedSections
end WP.NefFoundations
