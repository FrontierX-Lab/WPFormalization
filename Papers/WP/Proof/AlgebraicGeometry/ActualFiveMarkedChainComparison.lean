import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedChainUniversal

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

local notation "z" => IsLocalRing.closedPoint K
local notation "L" => projectiveLine K

variable {P : Chain X}

theorem Endpoint.located (A : Endpoint P q s) (i : Fin 5) (hi : i = A.a ∨ i = A.b) :
    s i z ∈ P.left.val ∧ s i z ∉ P.middle.val := by
  have ha : s i z ∈ P.left.val ∧ s i z ≠ P.x := by
    rcases hi with rfl | rfl
    · refine ⟨?_, A.firstAway⟩
      rw [← A.range, ← A.first]
      exact Set.mem_range_self _
    refine ⟨?_, A.secondAway⟩
    rw [← A.range, ← A.second]
    exact Set.mem_range_self _
  exact ⟨ha.1, fun hb => ha.2 (P.left_only _ ⟨_, _, P.left_ne, ha.1, hb⟩ ha.1)⟩

theorem labels_unique (A : Endpoint P q s) (B : Endpoint P.flip q s) (M : Centre P q s) :
    Function.Injective (![A.a, A.b, M.c, B.a, B.b] : Fin 5 → Fin 5) := by
  have hm : s M.c z ∈ P.middle.val := by
    rw [← M.range, ← M.mark]
    exact Set.mem_range_self _
  have ha := A.located A.a (.inl rfl)
  have ha' := A.located A.b (.inr rfl)
  have hb := B.located B.a (.inl rfl)
  have hb' := B.located B.b (.inr rfl)
  have h₁ : A.a ≠ B.a := fun e => Set.disjoint_left.mp P.separate ha.1 (e.symm ▸ hb.1)
  have h₂ : A.a ≠ B.b := fun e => Set.disjoint_left.mp P.separate ha.1 (e.symm ▸ hb'.1)
  have h₃ : A.b ≠ B.a := fun e => Set.disjoint_left.mp P.separate ha'.1 (e.symm ▸ hb.1)
  have h₄ : A.b ≠ B.b := fun e => Set.disjoint_left.mp P.separate ha'.1 (e.symm ▸ hb'.1)
  have h₅ : A.a ≠ M.c := fun e => ha.2 (e.symm ▸ hm)
  have h₆ : A.b ≠ M.c := fun e => ha'.2 (e.symm ▸ hm)
  have h₇ : B.a ≠ M.c := fun e => hb.2 (e.symm ▸ hm)
  have h₈ : B.b ≠ M.c := fun e => hb'.2 (e.symm ▸ hm)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [A.ne, B.ne, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, A.ne.symm, B.ne.symm,
      h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, h₆.symm, h₇.symm, h₈.symm] at h ⊢

def chainMarks (a m b : L ⟶ X) : Fin 5 → (Spec (CommRingCat.of K) ⟶ X) :=
  ![specialPoint K 1 ≫ a, specialPoint K 2 ≫ a, specialPoint K 2 ≫ m,
    specialPoint K 1 ≫ b, specialPoint K 2 ≫ b]

theorem presentation [IsAlgClosed K] [IsReduced X] [ConnectedSpace ↥X]
    (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)] (hc : Nat.card (IrreducibleComponent X) = 3) :
    ∃ (a m b : L ⟶ X) (π : Equiv.Perm (Fin 5)),
      Glued a m b ∧ a ≫ q = lineStructureMorphism K ∧ m ≫ q = lineStructureMorphism K ∧
      b ≫ q = lineStructureMorphism K ∧ ∀ i, chainMarks a m b i = s (π i) := by
  have ht := actualField_rationalComponentStable_of_closedLineComponents q h s hs
    (actualGenusZero_closedComponent_exists_line q h)
  obtain ⟨C⟩ := chain_exists h ht hc
  obtain ⟨A⟩ := C.endpoint_exists h hs ht
  obtain ⟨B⟩ := C.flip.endpoint_exists h hs ht
  obtain ⟨M⟩ := C.centre_exists h hs ht
  let e := Equiv.ofBijective _ ⟨labels_unique A B M,
    Finite.surjective_of_injective (labels_unique A B M)⟩
  refine ⟨A.line, M.line, B.line, e, C.glued h A B M, A.base, M.base, B.base, ?_⟩
  intro i
  fin_cases i
  · exact A.first
  · exact A.second
  · exact M.mark
  · exact B.first
  exact B.second

/-- Every two actual maximally degenerate stable five-marked rational geometric
fibres are isomorphic after permuting the labels. -/
theorem comparison [IsAlgClosed K] [IsReduced X] [ConnectedSpace ↥X]
    {Y : Scheme.{0}} [IsReduced Y] [ConnectedSpace ↥Y]
    {r : Y ⟶ Spec (CommRingCat.of K)} {t : Fin 5 → (Spec (CommRingCat.of K) ⟶ Y)}
    (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)] (hc : Nat.card (IrreducibleComponent X) = 3)
    (h' : PrestableFieldFibre r 0) (ht : ∀ i, t i ≫ r = 𝟙 _)
    [Finite (MarkedFamilyIso r r t t)] (hc' : Nat.card (IrreducibleComponent Y) = 3) :
    ∃ π : Equiv.Perm (Fin 5), Nonempty (MarkedFamilyIso q r s (fun i => t (π i))) := by
  obtain ⟨a, m, b, π, hp, ha, hm, hb, hx⟩ := presentation h hs hc
  obtain ⟨l, c, d, σ, hq, hl, he, hd, hy⟩ := presentation h' ht hc'
  obtain ⟨e, ea, em, eb⟩ := hp.iso hq
  refine ⟨π.symm.trans σ, ⟨e, hp.hom_ext ?_ ?_ ?_, ?_⟩⟩
  · rw [← Category.assoc, ea, hl, ha]
  · rw [← Category.assoc, em, he, hm]
  · rw [← Category.assoc, eb, hd, hb]
  intro i
  obtain ⟨j, rfl⟩ := π.surjective i
  change s (π j) ≫ e.hom = t (σ (π.symm (π j)))
  rw [π.symm_apply_apply, ← hx, ← hy]
  fin_cases j <;> simp [chainMarks, Category.assoc, ea, em, eb]

end Chain

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
