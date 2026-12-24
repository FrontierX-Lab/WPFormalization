import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedComponentCoordinates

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

/-- Ordered component with the first coordinate at the node and two others at marks. -/
structure Endpoint (P : Chain X) (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X)) where
  line : projectiveLine K ⟶ X
  closed : IsClosedImmersion line
  range : Set.range line = P.left.val
  base : line ≫ q = lineStructureMorphism K
  node : (specialPoint K 0 ≫ line) (IsLocalRing.closedPoint K) = P.x
  nodeOver : specialPoint K 0 ≫ line ≫ q = 𝟙 _
  a : Fin 5
  b : Fin 5
  ne : a ≠ b
  first : specialPoint K 1 ≫ line = s a
  second : specialPoint K 2 ≫ line = s b
  firstAway : s a (IsLocalRing.closedPoint K) ≠ P.x
  secondAway : s b (IsLocalRing.closedPoint K) ≠ P.x

variable (P : Chain X) (j : projectiveLine K ⟶ X) [IsClosedImmersion j]
    (hr : Set.range j = P.left.val) (x : projectiveLine K) (hx : j x = P.x)

include hr hx in
private theorem special_mark {y : projectiveLine K}
    (hy : y ∈ componentSpecialSet s P.left.val j) (hne : y ≠ x) :
    ∃ i, s i (IsLocalRing.closedPoint K) = j y := by
  rcases hy with ⟨i, t, ht⟩ | ⟨W, hW, hne', hW'⟩
  · exact ⟨i, (congrArg (s i) (Subsingleton.elim _ t)).trans ht⟩
  have hb : j y ∈ irreducibleComponentOverlap X :=
    ⟨⟨W, hW⟩, P.left, fun a => hne' (congrArg Subtype.val a), hW',
      hr.le (Set.mem_range_self _)⟩
  exact False.elim (hne (j.injective
    ((P.left_only _ hb (hr.le (Set.mem_range_self _))).trans hx.symm)))

variable (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)

include h hs in
theorem endpoint_exists [IsAlgClosed K] (ht : RationalComponentStable q s) :
    Nonempty (Endpoint P q s) := by
  obtain ⟨i, hc, ho, hi, hb⟩ := ht P.left.val P.left.property
  obtain ⟨z, hz⟩ := hi.ge P.xl
  let S := componentSpecialSet s P.left.val i
  have hZ : z ∈ S := Or.inr ⟨P.middle.val, P.middle.property, fun a =>
    P.left_ne (Subtype.ext a.symm), hz.symm ▸ P.xm⟩
  have hn : 1 < (S \ {z}).encard := by
    by_contra! ha
    have he := Set.encard_sdiff_singleton_add_one hZ
    have hr' : S.encard ≤ 1 + 1 := he ▸ add_le_add_left ha 1
    exact (show ¬(3 : ENat) ≤ 1 + 1 by decide) (hb.trans hr')
  obtain ⟨u, hu, v, hv, huv⟩ := Set.one_lt_encard_iff_nontrivial.mp hn
  have hu' : u ≠ z := hu.2
  have hv' : v ≠ z := hv.2
  obtain ⟨a, ha⟩ := special_mark P i hi z hz hu.1 hu'
  obtain ⟨b, hb'⟩ := special_mark P i hi z hz hv.1 hv'
  let w : Fin 3 → projectiveLine K := ![z, u, v]
  have hw : Function.Injective w := by
    intro a b he
    fin_cases a <;> fin_cases b <;>
      simp [w, hu', hv', huv, hu'.symm, hv'.symm, huv.symm] at he ⊢
  have hw' (l : Fin 3) : w l ∈ S := by
    fin_cases l
    · exact hZ
    · exact hu.1
    · exact hv.1
  obtain ⟨N⟩ := normalize P.left h hs i hi ho w hw hw'
  have := h.proper
  refine ⟨⟨N.line, N.closed, N.range, N.base, (N.point 0).trans hz,
    N.section_eq 0, a, b, ?_, normalize_mark P.left _ N 1 _ (hs a) ha,
    normalize_mark P.left _ N 2 _ (hs b) hb', ?_, ?_⟩⟩
  · intro e
    exact huv (i.injective (ha.symm.trans
      ((congrArg (fun k => s k (IsLocalRing.closedPoint K)) e).trans hb')))
  · rw [ha, ← hz]
    exact i.injective.ne hu'
  rw [hb', ← hz]
  exact i.injective.ne hv'

/-- The central component is ordered by its two nodes and its unique remaining mark. -/
structure Centre (P : Chain X) (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X)) where
  line : projectiveLine K ⟶ X
  closed : IsClosedImmersion line
  range : Set.range line = P.middle.val
  base : line ≫ q = lineStructureMorphism K
  node₀ : (specialPoint K 0 ≫ line) (IsLocalRing.closedPoint K) = P.x
  node₁ : (specialPoint K 1 ≫ line) (IsLocalRing.closedPoint K) = P.y
  over₀ : specialPoint K 0 ≫ line ≫ q = 𝟙 _
  over₁ : specialPoint K 1 ≫ line ≫ q = 𝟙 _
  c : Fin 5
  mark : specialPoint K 2 ≫ line = s c

include h hs in
theorem centre_exists [IsAlgClosed K] (ht : RationalComponentStable q s) :
    Nonempty (Centre P q s) := by
  obtain ⟨i, hc, ho, hi, hb⟩ := ht P.middle.val P.middle.property
  obtain ⟨u, hu⟩ := hi.ge P.xm
  obtain ⟨v, hv⟩ := hi.ge P.ym
  have huv : u ≠ v := fun e => P.ne (hu.symm.trans ((congrArg i e).trans hv))
  let S := componentSpecialSet s P.middle.val i
  have hu' : u ∈ S := Or.inr ⟨_, P.left.property, fun e =>
    P.left_ne (Subtype.ext e), hu.symm ▸ P.xl⟩
  have hv' : v ∈ S := Or.inr ⟨_, P.right.property, fun e =>
    P.right_ne (Subtype.ext e), hv.symm ▸ P.yr⟩
  have hn : ¬ S ⊆ {u, v} := by
    intro e
    have hle := Set.encard_le_encard e
    rw [Set.encard_pair huv] at hle
    exact (show ¬ (3 : ENat) ≤ 2 by decide) (hb.trans hle)
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hn
  have hx : z ≠ u := fun e => hz' (.inl e)
  have hy : z ≠ v := fun e => hz' (.inr e)
  have hm : ∃ k, s k (IsLocalRing.closedPoint K) = i z := by
    rcases hz with ⟨k, t, he⟩ | ⟨W, hW, e, he⟩
    · exact ⟨k, (congrArg (s k) (Subsingleton.elim _ t)).trans he⟩
    have hn' : i z ∈ irreducibleComponentOverlap X :=
      ⟨⟨W, hW⟩, P.middle, fun a => e (congrArg Subtype.val a), he, hi.le (Set.mem_range_self _)⟩
    rcases P.only _ hn' with h₀ | h₁
    · exact (hx (i.injective (h₀.trans hu.symm))).elim
    exact (hy (i.injective (h₁.trans hv.symm))).elim
  obtain ⟨c, hct⟩ := hm
  let w : Fin 3 → projectiveLine K := ![u, v, z]
  have hw : Function.Injective w := by
    intro a b he
    fin_cases a <;> fin_cases b <;>
      simp [w, hx, hy, huv, hx.symm, hy.symm, huv.symm] at he ⊢
  have hw' (l : Fin 3) : w l ∈ S := by
    fin_cases l
    · exact hu'
    · exact hv'
    exact hz
  obtain ⟨N⟩ := normalize P.middle h hs i hi ho w hw hw'
  have := h.proper
  exact ⟨N.line, N.closed, N.range, N.base, (N.point 0).trans hu, (N.point 1).trans hv,
    N.section_eq 0, N.section_eq 1, c, normalize_mark P.middle _ N 2 _ (hs c) hct⟩

end Chain

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
