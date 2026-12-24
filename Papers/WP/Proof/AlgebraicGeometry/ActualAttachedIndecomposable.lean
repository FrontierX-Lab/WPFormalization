import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedSeparatingExtension
import Papers.WP.Proof.External.IntersectionTheory

/-! Reduction to curves which have no separating decomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

open WP.Geometry.Prestable

open Cutting

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {g d m l n : ℕ}
    {K : Type} [Field K] [Algebra V K]
local notation "S" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap V K

/-- A geometric decomposition through a single marked point. Both parts are stable,
the legs are closed, and the ordering of the remaining labels is arbitrary. -/
def Splits (H : StableMarkedCurveFamily k g n) : Prop :=
  ∃ (a b r s : ℕ), a + b = g ∧ r + s = n ∧ 2 < 2 * a + (r + 1) ∧
    2 < 2 * b + (s + 1) ∧
    ∃ (F : StableMarkedCurveFamily k (a + b) (r + s))
      (A : StableMarkedCurveFamily k a (r + 1)) (B : StableMarkedCurveFamily k b (s + 1))
      (σ : Equiv.Perm (Fin (r + s))) (i : A.prestable.curve ⟶ F.prestable.curve)
      (j : B.prestable.curve ⟶ F.prestable.curve),
      HEq F H ∧ IsClosedImmersion i ∧ IsClosedImmersion j ∧
      i ≫ F.prestable.projection = A.prestable.projection ∧
      j ≫ F.prestable.projection = B.prestable.projection ∧
      IsPullback (A.prestable.marks (Fin.last r)) (B.prestable.marks (Fin.last s)) i j ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      F.prestable.marks ∘ σ = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
        (fun t => B.prestable.marks t.castSucc ≫ j)

omit [IsDomain V] [ValuationRing V] in
theorem undo_permutation (H : StableMarkedCurveFamily k g n) (σ : Equiv.Perm (Fin n))
    (h : ModelExists V (relabelStableFamily H σ)) : ModelExists V H := by
  obtain ⟨D,⟨e⟩⟩ := h
  exact ⟨relabelStableFamily D σ.symm, ⟨(relabelStableFamily_cancel H σ).inv ≫
    (relabelStableFamilyFunctor σ.symm).map e ≫
    (relabelStableFamily_cartesianIso D σ.symm η).hom⟩⟩

/-- The dimension drops strictly on each side of the separating node. -/
theorem split_step (H : StableMarkedCurveFamily k g n) (h : Splits H)
    (ih : ∀ {d m : ℕ}, 2 < 2 * d + m → WP.dimension d m < WP.dimension g n →
      ∀ D : StableMarkedCurveFamily k d m, ModelExists V D) : ModelExists V H := by
  obtain ⟨a,b,r,s,ha,hb,h₁,h₂,F,A,B,σ,i,j,he,hi',hj',hi,hj,hp,hc,hm⟩ := h
  subst g
  subst n
  obtain rfl := eq_of_heq he
  let _ := F.prestable.flat
  let _ := F.prestable.reduced
  let _ := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian F.prestable.projection
  have hA := ih h₁ (by unfold WP.dimension; omega) A
  have hB := ih h₂ (by unfold WP.dimension; omega) B
  have hpush := pushout_of_cover hp hc
  exact undo_permutation F σ (separating A B (relabelStableFamily F σ) i j hi hj
    hpush hm hA hB)

theorem induction (h : ∀ {g n : ℕ}, 2 < 2 * g + n →
    ∀ F : StableMarkedCurveFamily k g n, ¬ Splits F → ModelExists V F)
    (hr : 2 < 2 * g + n) (H : StableMarkedCurveFamily k g n) : ModelExists V H := by
  induction ed : WP.dimension g n using Nat.strong_induction_on generalizing g n with
  | h d' ih =>
    by_cases hs : Splits H
    · apply split_step H hs
      intro d m he hd D
      exact ih _ (hd.trans_eq ed) he D rfl
    · exact h hr H hs

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
