import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedSpecialCount
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOneExceptionalLine

/-! The two possible attachment patterns for the exceptional projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g (m + 1))
    (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve)
    (k : Fin (m + 1)) (j : Fin (n + 1))

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev z := IsLocalRing.closedPoint K
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := ν F e j ≫ i F e j ≫ q F

variable [IsProper (q F)] [IsReduced (X F)] [IsNoetherian (X F)]

private abbrev μ := Sigma.ι (fun l => actualIntegralSchemeNormalization
  (actualReducedCurveComponent (e l))) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev noMarks : Fin 0 → (Spec (CommRingCat.of K) ⟶ X F) := Fin.elim0
private abbrev M := actualSelectedMarksOnComponent F e j k.succAboveEmb

/-- The original conductor branches on the given normalized component. -/
abbrev actualForgetOneBranches := originalNormalizedSpecialPoints (q F) e (noMarks F) j

variable [PreconnectedSpace (X F)]

set_option maxHeartbeats 2000000 in
-- The sole component case uses the native cohomology comparison on the smooth curve.
private theorem has_branch (h : ActualForgetOneExceptional F e k j)
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim (X F) ≤ 1)
    (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology (q F) 1) = g)
    (hCount : Nat.card (actualForgetOneBranches F e j) + Nat.card (M F e k j) = 2) :
    0 < Nat.card (actualForgetOneBranches F e j) := by
  classical
  have hs : ∀ a, noMarks F a ≫ q F = 𝟙 _ := fun a => Fin.elim0 a
  let _ : Finite ↥(actualNormalizedComponentSpecialDivisor (q F) e (noMarks F) j hs) :=
    actualNormalizedComponentSpecialDivisor_finite (q F) e _ j hs hNodal hDim
  let _ : Finite (actualForgetOneBranches F e j) := Finite.of_equiv
    (actualNormalizedComponentSpecialDivisor (q F) e (noMarks F) j hs)
    (actualNormalizedComponentSpecialDivisor_pointEquiv (q F) e _ j hs hNodal hDim)
  by_contra hzero
  have hempty : ¬ (actualForgetOneBranches F e j).Nonempty := by
    rintro ⟨x, hx⟩
    let _ : Nonempty (actualForgetOneBranches F e j) := ⟨⟨x, hx⟩⟩
    exact hzero Nat.card_pos
  have hn : n = 0 := by
    by_contra hn
    exact hempty (originalNormalizedSpecialPoints_nonempty_of_multiple_components (q F)
      e (noMarks F) hNodal hDim j (Nat.pos_of_ne_zero hn))
  have hall (x : X F) : x ∈ (e j).val := by
    have hx : x ∈ ⋃₀ irreducibleComponents ↥(X F) := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨Y, hY, hxY⟩ := hx
    obtain ⟨l, hl⟩ := e.surjective ⟨Y, hY⟩
    have hlj : l = j := Fin.ext (by have h₁ := l.isLt; have h₂ := j.isLt; omega)
    rw [hlj] at hl
    exact (congrArg Subtype.val hl).symm ▸ hxY
  have hm : Nat.card (M F e k j) = m := by
    let E : M F e k j ≃ Fin m :=
      ⟨Subtype.val, fun a => ⟨a, hall _⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr E, Nat.card_fin]
  have hEmpty : Set.range (actualNodalSingularι (q F)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hempty (originalNormalizedSpecialPoints_nonempty_of_meets_singular
      (q F) e (noMarks F) hNodal hDim j ⟨x, hall x, hx⟩)
  let _ : IsIso (μ F e j) :=
    actualSoleNormalizedComponent_isIso_of_empty_singular (q F) e hn j hEmpty
  have hRank := (nativeStructureCohomologyIso (μ F e j ≫ q F) (q F)
    (asIso (μ F e j)) rfl 1).finrank_eq
  have he : μ F e j ≫ q F = r F e j := by
    rw [show μ F e j = ν F e j ≫ i F e j from Sigma.ι_comp_desc _ _]
    exact Category.assoc _ _ _
  rw [he, h.1, hGenus] at hRank
  omega

set_option maxHeartbeats 1400000 in
-- Split the two remaining special points by the exact selected-mark count.
/-- A tail has one conductor branch and one retained marking. A bridge has
two branches and carries no retained marking. These exhaust the possibilities. -/
theorem ActualForgetOneExceptional.tail_or_bridge (h : ActualForgetOneExceptional F e k j)
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim (X F) ≤ 1)
    (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology (q F) 1) = g) :
    (Nat.card (actualForgetOneBranches F e j) = 1 ∧
      ∃! a : Fin m, s F (k.succAbove a) z ∈ (e j).val) ∨
    (Nat.card (actualForgetOneBranches F e j) = 2 ∧
      ∀ a : Fin m, s F (k.succAbove a) z ∉ (e j).val) := by
  have hc : Nat.card (actualForgetOneBranches F e j) + Nat.card (M F e k j) = 2 :=
    (actualSelectedNormalizedSpecialPointCount F e j k.succAboveEmb hNodal hDim).symm.trans h.2.1
  have hb := has_branch F e k j h hNodal hDim hRange hGenus hc
  by_cases ht : Nat.card (actualForgetOneBranches F e j) = 1
  · obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp (show Nat.card (M F e k j) = 1 by omega)
    exact Or.inl ⟨ht, a, a.property, fun b h => congrArg Subtype.val (ha ⟨b, h⟩)⟩
  · refine Or.inr ⟨by omega, ?_⟩
    intro a ha
    let _ : Nonempty (M F e k j) := ⟨⟨a, ha⟩⟩
    have hm : 0 < Nat.card (M F e k j) := Nat.card_pos
    omega

end WP.AlgebraicGeometry.MarkedCurves
