import Papers.WP.Proof.Geometry.ActualConicComponentSpecialPoints
import Mathlib.Data.Fintype.EquivFin

/-! The trinion component count on the genuine marked fibre and its
actual intersection locus. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable (X : Scheme.{0})

abbrev IrreducibleComponent := ↥(irreducibleComponents ↥X)

/-- Actual intersections of distinct irreducible components of the fibre. -/
def irreducibleComponentOverlap : Set ↥X :=
  {x | ∃ A B : IrreducibleComponent X, A ≠ B ∧ x ∈ A.val ∧ x ∈ B.val}

variable {X}

private theorem exists_mark_label {K : Type} [Field K]
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X)) {x : ↥X}
    (h : x ∈ markedSet s) : ∃ i, s i (groundPoint K) = x := by
  obtain ⟨i,z,hz⟩ := h
  exact ⟨i, (congrArg (s i) (Subsingleton.elim _ z)).trans hz⟩

/-- Actual component branches containing an actual overlap point. -/
abbrev actualOverlapBranches (X : Scheme.{0}) (x : ↥(irreducibleComponentOverlap X)) :=
  {Z : IrreducibleComponent X // x.val ∈ Z.val}

/-- Every actual labelled special-point incidence is charged to a marking
or to an actual component through an overlap point. -/
theorem actual_trinion_component_weighted_incidence_bound {K : Type} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X))
    [Finite (IrreducibleComponent X)] [Finite ↥(irreducibleComponentOverlap X)]
    (hStable : RationalComponentStable q s) :
    3 * Nat.card (IrreducibleComponent X) ≤ 3 + Nat.card (Sigma (actualOverlapBranches X)) := by
  classical
  let C := IrreducibleComponent X
  let N := irreducibleComponentOverlap X
  let M := markedSet s
  let I (Z : C) := {x : ↥X // x ∈ Z.val ∧ (x ∈ M ∨ x ∈ N)}
  let : Fintype C := Fintype.ofFinite C
  let : Fintype ↥N := Fintype.ofFinite ↥N
  let label (x : ↥M) : Fin 3 := (exists_mark_label s x.property).choose
  have hLabel (x : ↥M) : s (label x) (groundPoint K) = x.val :=
    (exists_mark_label s x.property).choose_spec
  let encode (p : Sigma I) : Fin 3 ⊕ Sigma (actualOverlapBranches X) :=
    if hx : p.2.val ∈ N then
      Sum.inr ⟨⟨p.2.val,hx⟩,⟨p.1,p.2.property.1⟩⟩
    else Sum.inl (label ⟨p.2.val,p.2.property.2.resolve_right hx⟩)
  have hEncode : Function.Injective encode := by
    rintro ⟨A,⟨x,hxA,hxS⟩⟩ ⟨B,⟨y,hyB,hyS⟩⟩ hab
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · have h : (⟨⟨x,hx⟩,⟨A,hxA⟩⟩ : Sigma (actualOverlapBranches X)) =
          ⟨⟨y,hy⟩,⟨B,hyB⟩⟩ :=
        Sum.inr.inj (by simpa only [encode,dite_eq_left hx,dite_eq_left hy] using hab)
      have hxy : x = y := congrArg (fun v : Sigma (actualOverlapBranches X) => v.1.val) h
      subst y
      have hAB : A = B := congrArg (fun p : actualOverlapBranches X ⟨x,hx⟩ => p.val)
        (sigma_mk_injective h)
      subst B
      rfl
    · simp only [encode,dite_eq_left hx,dite_eq_right hy,reduceCtorEq] at hab
    · simp only [encode,dite_eq_right hx,dite_eq_left hy,reduceCtorEq] at hab
    · let a : ↥M := ⟨x,hxS.resolve_right hx⟩
      let b : ↥M := ⟨y,hyS.resolve_right hy⟩
      have h : label a = label b :=
        Sum.inl.inj (by simpa only [encode,dite_eq_right hx,dite_eq_right hy] using hab)
      have hxy : x = y := (hLabel a).symm.trans
        ((congrArg (fun i => s i (groundPoint K)) h).trans (hLabel b))
      subst y
      have hAB : A = B := by
        by_contra hNe
        exact hx ⟨A,B,hNe,hxA,hyB⟩
      subst B
      rfl
  let : Finite (Sigma I) := Finite.of_injective encode hEncode
  let : ∀ Z, Finite (I Z) := fun Z => Finite.of_injective (Sigma.mk Z) sigma_mk_injective
  let : ∀ Z, Fintype (I Z) := fun Z => Fintype.ofFinite _
  have hEach (Z : C) : 3 ≤ Fintype.card (I Z) := by
    obtain ⟨j,hj,_hGround,hRange,hCard⟩ := hStable Z.val Z.property
    let : IsClosedImmersion j := hj
    let P := componentSpecialSet s Z.val j
    let f (p : ↥P) : I Z := by
      refine ⟨j p.val, hRange ▸ ⟨p.val,rfl⟩, ?_⟩
      rcases p.property with hMark | ⟨W,hW,hWN,hJW⟩
      · exact Or.inl hMark
      · exact Or.inr ⟨⟨W,hW⟩,Z,fun h => hWN (congrArg Subtype.val h),hJW,
          hRange ▸ ⟨p.val,rfl⟩⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext
      (j.isClosedEmbedding.injective (congrArg Subtype.val h))
    let : Finite ↥P := Finite.of_injective f hf
    let : Fintype ↥P := Fintype.ofFinite _
    change 3 ≤ P.encard at hCard
    rw [Set.encard, ENat.card_eq_coe_fintype_card] at hCard
    exact (ENat.natCast_le_natCast.mp hCard).trans (Fintype.card_le_of_injective f hf)
  have hUpper : Nat.card (Sigma I) ≤ 3 + Nat.card (Sigma (actualOverlapBranches X)) := by
    have h := Nat.card_le_card_of_injective encode hEncode
    simpa [Nat.card_sum] using h
  have hLower : 3 * Nat.card C ≤ Nat.card (Sigma I) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun Z _ => hEach Z)
    simpa [Nat.mul_comm] using h
  exact hLower.trans hUpper

/-- If the original fibre has at most two branches through each actual
component intersection, three distinct special points on every
component force the stated genuine overlap count. -/
theorem actual_trinion_component_incidence_bound {K : Type} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X))
    [Finite (IrreducibleComponent X)] [Finite ↥(irreducibleComponentOverlap X)]
    (hStable : RationalComponentStable q s)
    (hTwo : ∀ x : ↥(irreducibleComponentOverlap X),
      Nat.card {Z : IrreducibleComponent X // x.val ∈ Z.val} ≤ 2) :
    3 * Nat.card (IrreducibleComponent X) ≤ 3 + 2 * Nat.card ↥(irreducibleComponentOverlap X) := by
  classical
  let N := irreducibleComponentOverlap X
  let : Fintype ↥N := Fintype.ofFinite _
  let : ∀ x, Fintype (actualOverlapBranches X x) := fun x => Fintype.ofFinite _
  have hCount : Nat.card (Sigma (actualOverlapBranches X)) ≤ 2 * Nat.card ↥N := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ↥N))
      (fun x _ => show Fintype.card (actualOverlapBranches X x) ≤ 2 from by
        rw [← Nat.card_eq_fintype_card]
        exact hTwo x)
    simpa [Nat.mul_comm] using h
  exact (actual_trinion_component_weighted_incidence_bound q s hStable).trans
    (Nat.add_le_add_left hCount _)

/-- With the actual genus-zero overlap budget, there is exactly one
component in a three-pointed stable fibre. -/
theorem actual_trinion_irreducible_of_overlap_budget {K : Type} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X))
    [Finite (IrreducibleComponent X)] [Finite ↥(irreducibleComponentOverlap X)]
    (hStable : RationalComponentStable q s)
    (hTwo : ∀ x : ↥(irreducibleComponentOverlap X),
      Nat.card {Z : IrreducibleComponent X // x.val ∈ Z.val} ≤ 2)
    (hBudget : Nat.card ↥(irreducibleComponentOverlap X) + 1 ≤
      Nat.card (IrreducibleComponent X)) : IrreducibleSpace ↥X := by
  have h := actual_trinion_component_incidence_bound q s hStable hTwo
  have hOne : Nat.card (IrreducibleComponent X) = 1 := by omega
  obtain ⟨Z,hZ⟩ := Set.ncard_eq_one.mp hOne
  have hUniv : Z = Set.univ := by
    have hU := sUnion_irreducibleComponents (X := ↥X)
    rwa [hZ, Set.sUnion_singleton] at hU
  have hMem : Z ∈ irreducibleComponents ↥X := by rw [hZ]; exact Set.mem_singleton _
  apply (irreducibleSpace_def ↥X).mpr
  change IsIrreducible (Set.univ : Set ↥X)
  simpa only [hUniv] using hMem.1

/-- Anchor a branch at each actual overlap to measure independent
differences of component constants there. -/
def actualOverlapAnchor (X : Scheme.{0}) (x : ↥(irreducibleComponentOverlap X)) :
    actualOverlapBranches X x :=
  Classical.choice (by
    obtain ⟨A,_,_,hA,_⟩ := x.property
    exact ⟨⟨A,hA⟩⟩)

abbrev actualOverlapExtraBranches (X : Scheme.{0}) (x : ↥(irreducibleComponentOverlap X)) :=
  {A : actualOverlapBranches X x // A ≠ actualOverlapAnchor X x}

/-- Since every actual overlap has at least two components through it,
the actual number of incidences is at most twice its excess branch count. -/
theorem actualOverlap_incidence_le_twice_extra
    [Finite (IrreducibleComponent X)] [Finite ↥(irreducibleComponentOverlap X)] :
    Nat.card (Sigma (actualOverlapBranches X)) ≤
      2 * Nat.card (Sigma (actualOverlapExtraBranches X)) := by
  classical
  let N := irreducibleComponentOverlap X
  let : Fintype ↥N := Fintype.ofFinite _
  let : ∀ x, Fintype (actualOverlapBranches X x) := fun x => Fintype.ofFinite _
  let : ∀ x, Fintype (actualOverlapExtraBranches X x) := fun x => Fintype.ofFinite _
  have hEach (x : ↥N) : Fintype.card (actualOverlapBranches X x) ≤
      2 * Fintype.card (actualOverlapExtraBranches X x) := by
    obtain ⟨A,B,hAB,hA,hB⟩ := x.property
    have hNontrivial : Nontrivial (actualOverlapBranches X x) :=
      ⟨⟨⟨A,hA⟩,⟨B,hB⟩,fun h => hAB (congrArg Subtype.val h)⟩⟩
    have hTwo := Fintype.one_lt_card_iff_nontrivial.mpr hNontrivial
    have hExtra : Fintype.card (actualOverlapBranches X x) =
        Fintype.card (actualOverlapExtraBranches X x) + 1 := by
      simpa only [Fintype.card_option] using
        (Fintype.card_congr (Equiv.optionSubtypeNe (actualOverlapAnchor X x))).symm
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_sigma, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => hEach x)

/-- The budget on independent differences of constants yields the same
irreducibility conclusion with arbitrary numbers of actual branches. -/
theorem actual_trinion_irreducible_of_extraBranch_budget {K : Type} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X))
    [Finite (IrreducibleComponent X)] [Finite ↥(irreducibleComponentOverlap X)]
    (hStable : RationalComponentStable q s)
    (hBudget : Nat.card (Sigma (actualOverlapExtraBranches X)) + 1 ≤
      Nat.card (IrreducibleComponent X)) : IrreducibleSpace ↥X := by
  have h := actual_trinion_component_weighted_incidence_bound q s hStable
  have hExtra := actualOverlap_incidence_le_twice_extra (X := X)
  have hOne : Nat.card (IrreducibleComponent X) = 1 := by omega
  obtain ⟨Z,hZ⟩ := Set.ncard_eq_one.mp hOne
  have hUniv : Z = Set.univ := by
    have hU := sUnion_irreducibleComponents (X := ↥X)
    rwa [hZ, Set.sUnion_singleton] at hU
  have hMem : Z ∈ irreducibleComponents ↥X := by rw [hZ]; exact Set.mem_singleton _
  apply (irreducibleSpace_def ↥X).mpr
  change IsIrreducible (Set.univ : Set ↥X)
  simpa only [hUniv] using hMem.1

end WP.AlgebraicGeometry.MarkedCurves
