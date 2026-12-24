import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedBranchFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting all the actual branches of the original normalized conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 2400000 in
-- Comparing the two fibre descriptions uses the actual finite rational-point equivalences.
/-- Every original node contributes exactly two points to the original
normalized conductor, with the two branches of self-nodes included. -/
theorem actualNodalNormalizedConductor_card_eq_twice_singular
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    Nat.card ↥(actualNodalNormalizedConductor q) = 2 * Nat.card ↥(actualNodalSingularScheme q) := by
  classical
  let D := actualNodalSingularScheme q
  let W := actualNodalNormalizedConductor q
  let ν := (actualGenericStalkCoproductMap X).fromNormalization
  let i := actualNodalSingularι q
  let π : W ⟶ D := pullback.snd ν i
  let m := actualNodalNormalizedConductorMap q
  have hm : m = π ≫ i := pullback.condition
  let : Finite ↥D := actualNodalSingularScheme_finite q hNodal hDim
  let : Finite ↥W := actualNodalNormalizedConductor_finite q e hNodal hDim
  let : IsFinite ν := actualGenericStalkNormalization_isFinite q e
  let : LocallyOfFiniteType (m ≫ q) :=
    inferInstanceAs (LocallyOfFiniteType ((pullback.fst ν i ≫ ν) ≫ q))
  let : Fintype ↥D := Fintype.ofFinite _
  let k := IsLocalRing.closedPoint K
  let origin (d : D) := finiteReducedScheme_rationalPoint (i ≫ q) d ≫ i
  have originGround (d : D) : origin d ≫ q = 𝟙 _ := by
    rw [show origin d = finiteReducedScheme_rationalPoint (i ≫ q) d ≫ i from rfl,
      Category.assoc, finiteReducedScheme_rationalPoint_ground]
  have originPoint (d : D) : origin d k = i d :=
    congrArg i (finiteReducedScheme_rationalPoint_apply (i ≫ q) d k)
  have each (d : D) : Nat.card { w : W // π w = d } = 2 := by
    let s := origin d
    have hSing : ¬SmoothAt q (s k) := by
      change s k ∈ {x : X | ¬ SmoothAt q x}
      rw [← actualNodalSingularι_range]
      exact ⟨d, (originPoint d).symm⟩
    obtain ⟨nd⟩ := (hNodal (s k)).resolve_left hSing
    obtain ⟨E⟩ := actualNormalizedConductor_rationalNodeFibre_two q s (originGround d) nd
    let rationals (w : W) := finiteReducedScheme_rationalPoint (m ≫ q) w
    have hasGround {z : Spec (CommRingCat.of K) ⟶ W} (hz : z ≫ m = s) :
        z ≫ (m ≫ q) = 𝟙 _ := by rw [← Category.assoc, hz, originGround]
    let F : { w : W // π w = d } ≃
        { z : Spec (CommRingCat.of K) ⟶ W // z ≫ m = s } := {
      toFun := fun w => ⟨rationals w.val, by
        have hGround : (rationals w.val ≫ m) ≫ q = 𝟙 _ := by
          rw [Category.assoc, finiteReducedScheme_rationalPoint_ground]
        apply ext_of_apply_closedPoint_eq q hGround (originGround d)
        change m (rationals w.val k) = s k
        rw [show rationals w.val k = w.val from finiteReducedScheme_rationalPoint_apply _ _ _,
          hm, originPoint]
        exact congrArg i w.property⟩
      invFun := fun z => ⟨z.val k, by
        apply i.isClosedEmbedding.injective
        have hh : m (z.val k) = s k :=
          congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f k) z.property
        have hc := congrArg (fun f : W ⟶ X => f (z.val k)) hm
        exact (hc.symm.trans hh).trans (originPoint d)⟩
      left_inv := fun w => Subtype.ext (finiteReducedScheme_rationalPoint_apply _ _ _)
      right_inv := fun z => Subtype.ext (by
        apply ext_of_apply_closedPoint_eq (m ≫ q)
          (finiteReducedScheme_rationalPoint_ground _ _) (hasGround z.property)
        exact finiteReducedScheme_rationalPoint_apply _ _ _) }
    rw [Nat.card_congr (F.trans E.symm), Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (fun w : W => π w)).symm, Nat.card_sigma]
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

end WP.AlgebraicGeometry.MarkedCurves
