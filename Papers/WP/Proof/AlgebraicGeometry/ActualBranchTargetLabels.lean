import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOriginalMarkedModel
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchedTargetStableFamily
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineRationalPoints

/-! Write the ordered branch labels in finite affine coordinates and at infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

namespace Boundary

variable (B : Boundary K)

theorem injective : Function.Injective B.marks := by
  intro i j h
  by_contra hn
  exact Set.disjoint_left.mp (B.disjoint hn) (Set.mem_range_self (closedPoint K))
    ⟨closedPoint K, congrArg (fun p : k ⟶ L => p (closedPoint K)) h.symm⟩

/-- The distinguished infinity label is present as the original morphism. -/
theorem infinity : ∃ i, B.marks i = infinityPoint K := by
  have h : infinityPoint K (closedPoint K) ∈ (B.complement : Set L)ᶜ := B.anchors 2
  rw [B.support] at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i, ?_⟩
  rcases fieldPoint_eq_affine_or_infinity K (B.marks i) (B.ground i) with ⟨a,ha⟩ | h
  · change B.marks i (closedPoint K) = infinityPoint K (closedPoint K) at hi
    rw [ha] at hi
    exact (Set.disjoint_left.mp (affine_infinity_disjoint K a)
      (Set.mem_range_self (closedPoint K)) ⟨closedPoint K, hi.symm⟩).elim
  · exact h

/-- Relabel without changing a single original marking or point of the branch line. -/
theorem labels :
    ∃ (I : Type) (_ : Fintype I) (_ : Nontrivial I) (e : Option I ≃ Fin B.size)
      (x : I → K), Function.Injective x ∧ ∀ i, B.marks (e i) = SepTree.labelled x i := by
  classical
  obtain ⟨z,hz⟩ := B.infinity
  let I := {i : Fin B.size // i ≠ z}
  let e : Option I ≃ Fin B.size := Equiv.optionSubtypeNe z
  have hn : Nontrivial I := by
    have h := Fintype.card_congr e
    rw [Fintype.card_option, Fintype.card_fin] at h
    have hB := B.stable
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hfin (i : I) : ∃ a, B.marks i.val = affinePoint K a := by
    refine (fieldPoint_eq_affine_or_infinity K _ (B.ground i.val)).resolve_right ?_
    exact fun h => i.property (B.injective (h.trans hz.symm))
  choose x hx using hfin
  refine ⟨I, inferInstance, hn, e, x, ?_, ?_⟩
  · intro i j h
    apply Subtype.ext
    apply B.injective
    rw [hx, hx, h]
  · rintro (_ | i)
    · exact hz
    · exact hx i

end Boundary

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
