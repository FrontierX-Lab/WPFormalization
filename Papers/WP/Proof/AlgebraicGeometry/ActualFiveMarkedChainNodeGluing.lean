import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedEndCover

/-! The three-component boundary of a five-marked rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X)}

namespace Chain

local notation "L" => projectiveLine K
local notation "T" => Spec (CommRingCat.of K)

variable [IsAlgClosed K] {Z : Scheme.{0}}

theorem agree_at_node [IsProper q] {W : Scheme.{0}} (m : L ⟶ X) (j : W ⟶ X)
    [Mono m] [Mono j] (a : L ⟶ X) (i : L ⟶ W) (hi : i ≫ j = a)
    (x : T ⟶ pullback m j) (hx : x ≫ pullback.fst m j ≫ m ≫ q = 𝟙 _)
    (p : T ⟶ L) (hp : p ≫ m ≫ q = 𝟙 _)
    (hpt : (x ≫ pullback.fst m j ≫ m) (IsLocalRing.closedPoint K) =
      (p ≫ m) (IsLocalRing.closedPoint K))
    (ha : p ≫ m = specialPoint K 0 ≫ a) (f : L ⟶ Z) (d : W ⟶ Z)
    (hc : p ≫ f = specialPoint K 0 ≫ i ≫ d) :
    x ≫ pullback.fst m j ≫ f = x ≫ pullback.snd m j ≫ d := by
  have he : x ≫ pullback.fst m j ≫ m = p ≫ m :=
    ext_of_apply_closedPoint_eq q (by rw [Category.assoc, Category.assoc, hx])
      ((Category.assoc _ _ _).trans hp) hpt
  have he₁ : x ≫ pullback.fst m j = p :=
    (cancel_mono m).mp ((Category.assoc _ _ _).trans he)
  have he₂ : x ≫ pullback.snd m j = specialPoint K 0 ≫ i := by
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, ← pullback.condition, he, ha, hi]
  rw [← Category.assoc, he₁, ← Category.assoc x, he₂, Category.assoc, hc]

variable (P : Chain X) [IsNoetherian X]
local notation "Y" => otherComponentsSubscheme P.middle.val
local notation "j" => otherComponentsι P.middle.val

/-- The two equalities at the nodes imply compatibility on the scheme-theoretic
intersection, by nodality and the actual coproduct of its rational points. -/
theorem agree_on_nodes (h : PrestableFieldFibre q 0)
    (A : Endpoint P q s) (B : Endpoint P.flip q s) (M : Centre P q s)
    (i k : L ⟶ Y) (hi : i ≫ j = A.line) (hk : k ≫ j = B.line)
    (f : L ⟶ Z) (d : Y ⟶ Z)
    (hx : specialPoint K 0 ≫ f = specialPoint K 0 ≫ i ≫ d)
    (hy : specialPoint K 1 ≫ f = specialPoint K 0 ≫ k ≫ d) :
    pullback.fst M.line (j) ≫ f = pullback.snd M.line (j) ≫ d := by
  have := M.closed
  let : IsProper q := h.proper
  let : IsReduced (L) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  obtain ⟨p, hp, ⟨hc⟩⟩ := actualNodal_closedComponentIntersection_rationalPoints_isColimit
    q h P.middle.val P.middle.property M.line M.range
  apply Cofan.IsColimit.hom_ext hc
  intro t
  let z := (p t ≫ pullback.fst M.line (j) ≫ M.line) (IsLocalRing.closedPoint K)
  have hm : z ∈ P.middle.val := M.range.le (Set.mem_range_self _)
  have hz : z ∈ otherComponentSet P.middle.val := by
    unfold z
    rw [pullback.condition, ← range_otherComponentsι]
    exact Set.mem_range_self _
  obtain ⟨D, hd, hd', hdz⟩ := hz
  have hw : z ∈ irreducibleComponentOverlap X :=
    ⟨⟨D, hd⟩, P.middle, fun e => hd' (congrArg Subtype.val e), hdz, hm⟩
  rcases P.only z hw with e | e
  · have ha : specialPoint K 0 ≫ M.line = specialPoint K 0 ≫ A.line :=
      ext_of_apply_closedPoint_eq q ((Category.assoc _ _ _).trans M.over₀)
        ((Category.assoc _ _ _).trans A.nodeOver) (M.node₀.trans A.node.symm)
    exact agree_at_node M.line (j) A.line i hi (p t) (hp t) _ M.over₀
      (e.trans M.node₀.symm) ha f d hx
  have hb : specialPoint K 1 ≫ M.line = specialPoint K 0 ≫ B.line :=
    ext_of_apply_closedPoint_eq q ((Category.assoc _ _ _).trans M.over₁)
      ((Category.assoc _ _ _).trans B.nodeOver) (M.node₁.trans B.node.symm)
  exact agree_at_node M.line (j) B.line k hk (p t) (hp t) _ M.over₁
    (e.trans M.node₁.symm) hb f d hy

end Chain

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
