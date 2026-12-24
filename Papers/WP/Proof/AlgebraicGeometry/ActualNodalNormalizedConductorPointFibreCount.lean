import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedBranchFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints

/-! The actual normalized conductor has two points over each original node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)

private abbrev D := actualNodalSingularScheme q
private abbrev B := actualNodalNormalizedConductor q
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev b : B q ⟶ D q := pullback.snd f (g q)

set_option maxHeartbeats 2400000 in
-- At a specified original node the actual finite rational fibre is the standard pair of branches.
include e hNodal hDim in
/-- Each original node has exactly two points of the actual normalized conductor. -/
theorem actualNodalNormalizedConductor_fibre_ncard (x : D q) :
    ((b q) ⁻¹' {x}).ncard = 2 := by
  let d := g q
  let ν := f (X := X)
  let m := actualNodalNormalizedConductorMap q
  have hm : m = b q ≫ d := pullback.condition
  let _ : Finite ↥(D q) := actualNodalSingularScheme_finite q hNodal hDim
  let _ : Finite ↥(B q) := actualNodalNormalizedConductor_finite q e hNodal hDim
  let _ : IsFinite ν := actualGenericStalkNormalization_isFinite q e
  let _ : LocallyOfFiniteType (m ≫ q) :=
    inferInstanceAs (LocallyOfFiniteType ((pullback.fst ν d ≫ ν) ≫ q))
  let k := IsLocalRing.closedPoint K
  let s := finiteReducedScheme_rationalPoint (d ≫ q) x ≫ d
  have hs : s ≫ q = 𝟙 _ := by
    change (finiteReducedScheme_rationalPoint (d ≫ q) x ≫ d) ≫ q = _
    rw [Category.assoc, finiteReducedScheme_rationalPoint_ground]
  have hsp : s k = d x := congrArg d (finiteReducedScheme_rationalPoint_apply (d ≫ q) x k)
  have hSing : ¬ SmoothAt q (s k) := by
    change s k ∈ {y : X | ¬ SmoothAt q y}
    rw [← actualNodalSingularι_range]
    exact ⟨x, hsp.symm⟩
  obtain ⟨nd⟩ := (hNodal (s k)).resolve_left hSing
  obtain ⟨E⟩ := actualNormalizedConductor_rationalNodeFibre_two q s hs nd
  let P (w : B q) := finiteReducedScheme_rationalPoint (m ≫ q) w
  have over_ground {z : Spec (CommRingCat.of K) ⟶ B q} (hz : z ≫ m = s) :
      z ≫ (m ≫ q) = 𝟙 _ := by rw [← Category.assoc, hz, hs]
  let F : {w : B q // b q w = x} ≃ {z : Spec (CommRingCat.of K) ⟶ B q // z ≫ m = s} := {
    toFun := fun w => ⟨P w.val, by
      have hGround : (P w.val ≫ m) ≫ q = 𝟙 _ := by
        rw [Category.assoc, finiteReducedScheme_rationalPoint_ground]
      apply ext_of_apply_closedPoint_eq q hGround hs
      change m (P w.val k) = s k
      rw [show P w.val k = w.val from finiteReducedScheme_rationalPoint_apply _ _ _, hm, hsp]
      exact congrArg d w.property⟩
    invFun := fun z => ⟨z.val k, by
      apply d.isClosedEmbedding.injective
      have h := congrArg (fun h : Spec (CommRingCat.of K) ⟶ X => h k) z.property
      have h' := congrArg (fun h : B q ⟶ X => h (z.val k)) hm
      exact h'.symm.trans (h.trans hsp)⟩
    left_inv := fun w => Subtype.ext (finiteReducedScheme_rationalPoint_apply _ _ _)
    right_inv := fun z => Subtype.ext (by
      apply ext_of_apply_closedPoint_eq (m ≫ q)
        (finiteReducedScheme_rationalPoint_ground _ _) (over_ground z.property)
      exact finiteReducedScheme_rationalPoint_apply _ _ _) }
  change Nat.card {w : B q // b q w = x} = 2
  rw [Nat.card_congr (F.trans E.symm), Nat.card_eq_fintype_card, Fintype.card_bool]

end WP.AlgebraicGeometry.MarkedCurves
