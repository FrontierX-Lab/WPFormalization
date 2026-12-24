import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedChainNodeGluing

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

/-- The universal property of a chain of three projective lines with its
two ordered pairs of rational attaching points. -/
structure Glued (a m b : L ⟶ X) : Prop where
  left : specialPoint K 0 ≫ m = specialPoint K 0 ≫ a
  right : specialPoint K 1 ≫ m = specialPoint K 0 ≫ b
  desc : ∀ {Z : Scheme.{0}} (l c r : L ⟶ Z),
    specialPoint K 0 ≫ c = specialPoint K 0 ≫ l →
    specialPoint K 1 ≫ c = specialPoint K 0 ≫ r →
    ∃! d : X ⟶ Z, a ≫ d = l ∧ m ≫ d = c ∧ b ≫ d = r

theorem Glued.hom_ext {a m b : L ⟶ X} (P : Glued a m b) {Z : Scheme.{0}}
    {f g : X ⟶ Z} (ha : a ≫ f = a ≫ g) (hm : m ≫ f = m ≫ g) (hb : b ≫ f = b ≫ g) : f = g :=
  (P.desc (a ≫ g) (m ≫ g) (b ≫ g)
    (by rw [← Category.assoc, P.left, Category.assoc])
    (by rw [← Category.assoc, P.right, Category.assoc])).unique
      ⟨ha, hm, hb⟩ ⟨rfl, rfl, rfl⟩

theorem Glued.iso {a m b : L ⟶ X} (P : Glued a m b) {Z : Scheme.{0}} {l c r : L ⟶ Z}
    (Q : Glued l c r) : ∃ e : X ≅ Z, a ≫ e.hom = l ∧ m ≫ e.hom = c ∧ b ≫ e.hom = r := by
  obtain ⟨f, ⟨fa, fm, fb⟩, _⟩ := P.desc _ _ _ Q.left Q.right
  obtain ⟨g, ⟨gl, gc, gr⟩, _⟩ := Q.desc _ _ _ P.left P.right
  refine ⟨⟨f, g, P.hom_ext ?_ ?_ ?_, Q.hom_ext ?_ ?_ ?_⟩, fa, fm, fb⟩
  all_goals simp only [← Category.assoc, fa, fm, fb, gl, gc, gr, Category.comp_id]

/-- Gluing the two disjoint ends to the middle component recovers the
original nodal curve as a scheme. -/
theorem glued [IsAlgClosed K] [IsReduced X] (P : Chain X) (h : PrestableFieldFibre q 0)
    (A : Endpoint P q s) (B : Endpoint P.flip q s) (M : Centre P q s) :
    Glued A.line M.line B.line := by
  let : IsProper q := h.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  have := A.closed
  have := B.closed
  have := M.closed
  refine ⟨?_, ?_, ?_⟩
  · exact ext_of_apply_closedPoint_eq q ((Category.assoc _ _ _).trans M.over₀)
      ((Category.assoc _ _ _).trans A.nodeOver) (M.node₀.trans A.node.symm)
  · exact ext_of_apply_closedPoint_eq q ((Category.assoc _ _ _).trans M.over₁)
      ((Category.assoc _ _ _).trans B.nodeOver) (M.node₁.trans B.node.symm)
  intro Z l c r hl hr
  obtain ⟨i, k, d, hi, hk, hi', hk', hd⟩ := P.ends_desc A.line B.line A.range B.range l r
  let j := otherComponentsι P.middle.val
  have H := closedComponent_isPushout_with_otherComponents P.middle.val M.line M.range
  have he := P.agree_on_nodes h A B M i k hi hk c d (by rw [hi', hl]) (by rw [hk', hr])
  let f := H.desc c d he
  have hm : M.line ≫ f = c := H.inl_desc _ _ _
  have hj : j ≫ f = d := H.inr_desc _ _ _
  have ha : A.line ≫ f = l := by rw [← hi, Category.assoc, hj, hi']
  have hb : B.line ≫ f = r := by rw [← hk, Category.assoc, hj, hk']
  refine ⟨f, ⟨ha, hm, hb⟩, ?_⟩
  rintro g ⟨ga, gm, gb⟩
  apply H.hom_ext (gm.trans hm.symm)
  apply hd
  · rw [← Category.assoc, ← Category.assoc, hi, ga, ha]
  rw [← Category.assoc, ← Category.assoc, hk, gb, hb]

end Chain

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
