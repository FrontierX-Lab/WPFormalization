import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilFibre

/-! A reduced finite fibre avoiding any prescribed finite locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

open Polynomial

private theorem originalAffinePoint_inj :
    Function.Injective (fun a : K => affinePoint K a (IsLocalRing.closedPoint K)) := by
  let j := linePolynomialChart K false
  let p (a : K) := Spec.map (CommRingCat.ofHom (evalRingHom a)) (IsLocalRing.closedPoint K)
  intro a b h
  change j (p a) = j (p b) at h
  have e := j.isOpenEmbedding.injective h
  have ht : Polynomial.X - C a ∈ (p a).asIdeal := by
    change (Polynomial.X - C a).eval a ∈ IsLocalRing.maximalIdeal K
    rw [eval_sub, eval_X, eval_C, sub_self]
    exact Ideal.zero_mem _
  rw [e] at ht
  change (Polynomial.X - C a).eval b ∈ IsLocalRing.maximalIdeal K at ht
  rw [eval_sub, eval_X, eval_C, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, sub_eq_zero] at ht
  exact ht.symm


theorem reduced_fibre [CharZero K] [IsReduced X] (E : X ⟶ projectiveLine K)
    [IsFinite E] [Flat E] (S : Set X) (hS : S.Finite) :
    ∃ a : K, Finite ↥(pullback E (affinePoint K a)) ∧
      IsReduced (pullback E (affinePoint K a)) ∧
      Disjoint S (Set.range (pullback.fst E (affinePoint K a))) := by
  obtain ⟨bad, hb, hd⟩ := actualFiniteFlatProjectiveLine_reduced_affineFibres E
  let p (a : K) := affinePoint K a (IsLocalRing.closedPoint K)
  have hs : (p ⁻¹' (E '' S)).Finite := (hS.image E).preimage originalAffinePoint_inj.injOn
  let : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨a, ha⟩ := (hb.union hs).exists_notMem
  refine ⟨a, ?_, hd a (fun hx => ha (Or.inl hx)), ?_⟩
  · let f := pullback.snd E (affinePoint K a)
    have h := f.finite_preimage (Set.finite_univ (α := ↥(Spec (CommRingCat.of K))))
    exact Set.finite_univ_iff.mp (by simpa only [Set.preimage_univ] using h)
  · apply Set.disjoint_left.mpr
    rintro _ hx ⟨z,rfl⟩
    apply ha
    refine Or.inr ⟨_, hx, ?_⟩
    have hz : E (pullback.fst E (affinePoint K a) z) =
        affinePoint K a (pullback.snd E (affinePoint K a) z) :=
      congrArg (fun m : (pullback E (affinePoint K a) : Scheme.{0}) ⟶ projectiveLine K => m z)
        (pullback.condition (f := E) (g := affinePoint K a))
    exact hz.trans (congrArg (⇑(affinePoint K a)) (Subsingleton.elim _ _))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
