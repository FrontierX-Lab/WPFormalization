import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedBranch

/-! Classification of the actual four-pointed boundary up to ordered relabelling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin 4 → (Spec (CommRingCat.of K) ⟶ X)}

private theorem away {P : Pair X} (A : Branch P q s) (B : Branch P.swap q s)
    (i k : Fin 4) (hi : i = A.a ∨ i = A.b) (hk : k = B.a ∨ k = B.b) : i ≠ k := by
  intro he
  subst k
  let z := IsLocalRing.closedPoint K
  have left : s i z ∈ P.left.val ∧ s i z ≠ P.node := by
    rcases hi with rfl | rfl
    · exact ⟨A.range.le ⟨specialPoint K 1 z, congrArg (fun f => f z) A.first⟩, A.firstAway⟩
    exact ⟨A.range.le ⟨specialPoint K 2 z, congrArg (fun f => f z) A.second⟩, A.secondAway⟩
  have right : s i z ∈ P.right.val := by
    rcases hk with rfl | rfl
    · exact B.range.le ⟨specialPoint K 1 z, congrArg (fun f => f z) B.first⟩
    exact B.range.le ⟨specialPoint K 2 z, congrArg (fun f => f z) B.second⟩
  exact left.2 (P.only _ ⟨P.left, P.right, P.ne, left.1, right⟩)

private theorem label_injective {P : Pair X} (A : Branch P q s) (B : Branch P.swap q s) :
    Function.Injective (![A.a, A.b, B.a, B.b] : Fin 4 → Fin 4) := by
  have h₁ := away A B A.a B.a (Or.inl rfl) (Or.inl rfl)
  have h₂ := away A B A.a B.b (Or.inl rfl) (Or.inr rfl)
  have h₃ := away A B A.b B.a (Or.inr rfl) (Or.inl rfl)
  have h₄ := away A B A.b B.b (Or.inr rfl) (Or.inr rfl)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [A.ne, B.ne, h₁, h₂, h₃, h₄, A.ne.symm, B.ne.symm, h₁.symm, h₂.symm,
      h₃.symm, h₄.symm] at h ⊢

/-- The four ordered markings on a normalized pair of components. -/
def pairMarks (a b : projectiveLine K ⟶ X) : Fin 4 → (Spec (CommRingCat.of K) ⟶ X) :=
  ![specialPoint K 1 ≫ a, specialPoint K 2 ≫ a, specialPoint K 1 ≫ b, specialPoint K 2 ≫ b]

variable [IsAlgClosed K]

/-- Every reducible geometric four-pointed rational curve has the same pushout
description with some relabelling of its four original ordered sections. -/
theorem boundary_presentation [IsReduced X] [Nonempty ↥X]
    (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)] (hr : ¬ IrreducibleSpace ↥X) :
    ∃ (a b : projectiveLine K ⟶ X) (π : Equiv.Perm (Fin 4)),
      IsPushout (specialPoint K 0) (specialPoint K 0) a b ∧
      a ≫ q = lineStructureMorphism K ∧ b ≫ q = lineStructureMorphism K ∧
      ∀ i, pairMarks a b i = s (π i) := by
  have ht := actualField_rationalComponentStable_of_closedLineComponents q h s hs
    (actualGenusZero_closedComponent_exists_line q h)
  obtain ⟨P⟩ := exists_pair h ht hr
  obtain ⟨A⟩ := branch_exists P h hs ht
  obtain ⟨B⟩ := branch_exists P.swap h hs ht
  have ha := A.closed
  have hb := B.closed
  have hp := h.proper
  let e := Equiv.ofBijective _ ⟨label_injective A B, Finite.surjective_of_injective
    (label_injective A B)⟩
  refine ⟨A.line, B.line, e, ?_, A.base, B.base, ?_⟩
  · apply P.pushout h _ _ A.range B.range _ _ A.nodeOver
    exact ext_of_apply_closedPoint_eq q ((Category.assoc _ _ _).trans A.nodeOver)
      ((Category.assoc _ _ _).trans B.nodeOver) (A.node.trans B.node.symm)
  intro i
  fin_cases i
  · exact A.first
  · exact A.second
  · exact B.first
  · exact B.second

/-- Any two genuine reducible stable four-pointed rational fibres are isomorphic
over the given algebraically closed field after permuting their original markings. -/
theorem boundary_comparison {Y : Scheme.{0}} [IsReduced X] [Nonempty ↥X]
    [IsReduced Y] [Nonempty ↥Y]
    {r : Y ⟶ Spec (CommRingCat.of K)} {t : Fin 4 → (Spec (CommRingCat.of K) ⟶ Y)}
    (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)] (hr : ¬ IrreducibleSpace ↥X)
    (h' : PrestableFieldFibre r 0) (ht : ∀ i, t i ≫ r = 𝟙 _)
    [Finite (MarkedFamilyIso r r t t)] (hr' : ¬ IrreducibleSpace ↥Y) :
    ∃ π : Equiv.Perm (Fin 4), Nonempty (MarkedFamilyIso q r s (fun i => t (π i))) := by
  obtain ⟨a, b, π, he, ha, hb, hx⟩ := boundary_presentation h hs hr
  obtain ⟨c, d, σ, hf, hc, hd, hy⟩ := boundary_presentation h' ht hr'
  let e := IsPushout.isoIsPushout _ _ he hf
  have he₁ : a ≫ e.hom = c := IsPushout.inl_isoIsPushout_hom _ _ he hf
  have he₂ : b ≫ e.hom = d := IsPushout.inr_isoIsPushout_hom _ _ he hf
  refine ⟨π.symm.trans σ, ⟨e, ?_, ?_⟩⟩
  · apply he.hom_ext
    · rw [← Category.assoc, he₁, hc, ha]
    rw [← Category.assoc, he₂, hd, hb]
  intro i
  obtain ⟨j, rfl⟩ := π.surjective i
  change s (π j) ≫ e.hom = t (σ (π.symm (π j)))
  rw [π.symm_apply_apply, ← hx, ← hy]
  fin_cases j <;> simp [pairMarks, Category.assoc, he₁, he₂]

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
