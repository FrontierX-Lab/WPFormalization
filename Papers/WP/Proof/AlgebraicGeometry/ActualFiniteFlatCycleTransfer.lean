import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFieldCycleDegree
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The cycle of an actual finite flat closed fibre pushes forward to the rank
times its base point. The coefficient contains the local scheme multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Function.locallyFinsuppWithin

namespace WP.AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

private theorem residueDegree_closedImmersion (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    f.residueDegree x = 1 := by
  have hs : Function.Surjective (f.residueFieldMap x) := by
    intro a
    obtain ⟨b, rfl⟩ := X.residue_surjective x a
    obtain ⟨t, ht⟩ := f.stalkMap_surjective x b
    refine ⟨Y.residue (f x) t, ?_⟩
    have e := congrArg (fun h : Y.presheaf.stalk (f x) ⟶ X.residueField x => h t)
      (Scheme.residue_residueFieldMap f x)
    exact e.trans (congrArg (X.residue x) ht)
  let K := Y.residueField (f x)
  let L := X.residueField x
  let : Algebra K L := (f.residueFieldMap x).hom.toAlgebra
  let e : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L) ⟨RingHom.injective _, hs⟩
  change Module.finrank K L = 1
  rw [← e.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]

private theorem pushforward_congr (f g : X ⟶ Y) [IsProper f] [IsProper g] (h : f = g)
    (c : AlgebraicCycle X ℤ) :
    actualProperCyclePushforward f c = actualProperCyclePushforward g c := by
  subst g
  rfl

private theorem pushforward_at_field {K : Type u} [Field K]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (c : AlgebraicCycle X ℤ) :
    actualProperCyclePushforward p c = single (default : Spec (CommRingCat.of K))
      (actualProperCycleDegree p c) := by
  classical
  ext x
  have h : x = (default : Spec (CommRingCat.of K)) := Subsingleton.elim _ _
  rw [h]
  simp only [single_apply]
  rfl

/-- The actual finite flat fibre over a closed point gives a zero-cycle on the source
whose proper pushforward is the base point with coefficient equal to the finite flat rank. -/
theorem exists_actualFiniteFlatClosedFibreCycle_pushforward [DecidableEq Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (y : Y) (hy : IsClosed ({y} : Set Y)) :
    ∃ c : AlgebraicCycle X ℤ, (∀ x ∈ Function.support c, IsClosed ({x} : Set X)) ∧
      actualProperCyclePushforward f c = single y (f.finrank y : ℤ) := by
  classical
  let i := Y.fromSpecResidueField y
  let : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hy
  let : IsProper i := inferInstanceAs (IsProper (Y.fromSpecResidueField y))
  let a := pullback.fst f i
  let b := pullback.snd f i
  let : IsProper a := MorphismProperty.pullback_fst (P := @IsProper) f i inferInstance
  let : IsProper b := MorphismProperty.pullback_snd (P := @IsProper) f i inferInstance
  obtain ⟨c, hc, hd⟩ := exists_actualFiniteFlatFibreFundamentalCycle f y
  refine ⟨actualProperCyclePushforward a c, actualProperCyclePushforward_closed_support a c hc, ?_⟩
  calc
    actualProperCyclePushforward f (actualProperCyclePushforward a c) =
        actualProperCyclePushforward (a ≫ f) c := actualProperCyclePushforward_comp a f c
    _ = actualProperCyclePushforward (b ≫ i) c :=
      pushforward_congr _ _ pullback.condition c
    _ = actualProperCyclePushforward i (actualProperCyclePushforward b c) :=
      (actualProperCyclePushforward_comp b i c).symm
    _ = single y (f.finrank y : ℤ) := by
      have hb := @pushforward_at_field _ (Y.residueField y) _ b
        (show IsProper b from inferInstance) c
      rw [hb, hd, actualProperCyclePushforward_single,
        residueDegree_closedImmersion, Nat.cast_one, mul_one, Scheme.fromSpecResidueField_apply]

end WP.AlgebraicGeometry
