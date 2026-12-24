import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedSpecialPoints

/-! Stability after attaching two rational trees at a section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree TopologicalSpace
open Scheme.IdealSheafData

variable [IsAlgClosed K] [IsReduced X] [IsReduced Y] [IsReduced Z]
    {p : X ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)}
    {r : Z ⟶ Spec (CommRingCat.of K)}
    {a : Fin (m + 1) → (Spec (CommRingCat.of K) ⟶ X)}
    {b : Fin (l + 1) → (Spec (CommRingCat.of K) ⟶ Y)}

/-- A genus-zero prestable fibre obtained by identifying the last two
sections is stable for the concatenation of all the other sections. -/
theorem finite_glue (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hP : PrestableFieldFibre p 0) (hQ : PrestableFieldFibre q 0) (hR : PrestableFieldFibre r 0)
    (hi : i ≫ r = p) (hj : j ≫ r = q)
    (hs : IsPullback (a (Fin.last m)) (b (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (ha : ∀ t, a t ≫ p = 𝟙 _) (hb : ∀ t, b t ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso p p a a)] [Finite (MarkedFamilyIso q q b b)] :
    Finite (MarkedFamilyIso r r
      (Fin.addCases (fun t => a t.castSucc ≫ i) (fun t => b t.castSucc ≫ j))
      (Fin.addCases (fun t => a t.castSucc ≫ i) (fun t => b t.castSucc ≫ j))) := by
  let c : Fin (m + l) → (k ⟶ Z) :=
    Fin.addCases (fun t => a t.castSucc ≫ i) (fun t => b t.castSucc ≫ j)
  have hx := actualField_rationalComponentStable_of_closedLineComponents p hP a ha
    (actualGenusZero_closedComponent_exists_line p hP)
  have hy := actualField_rationalComponentStable_of_closedLineComponents q hQ b hb
    (actualGenusZero_closedComponent_exists_line q hQ)
  let : Nonempty ↥Z := ⟨i (a (Fin.last m) (groundPoint K))⟩
  let : ConnectedSpace ↥Z := actualFieldScheme_connected_of_groundConstants_surjective r
    hR.constants.surjective
  have ht : RationalComponentStable r c := by
    intro D hd
    have h : D ⊆ Set.range i ∨ D ⊆ Set.range j :=
      isPreirreducible_iff_isClosed_union_isClosed.mp hd.1.2 _ _
        i.isClosedEmbedding.isClosed_range j.isClosedEmbedding.isClosed_range
        (by rw [hc]; exact Set.subset_univ _)
    rcases h with h | h
    · exact stable_side hi hs hx hy (fun t =>
        ⟨Fin.castAdd l t, by simp only [c, Fin.addCases_left]⟩) hd h
    exact stable_side hj hs.flip hy hx (fun t =>
      ⟨Fin.natAdd m t, by simp only [c, Fin.addCases_right]⟩) hd h
  apply RationalTree.finite_of_component_stability hR ht
  intro t
  cases t using Fin.addCases with
  | left t => simp only [c, Fin.addCases_left, Category.assoc, hi, ha]
  | right t => simp only [c, Fin.addCases_right, Category.assoc, hj, hb]

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
