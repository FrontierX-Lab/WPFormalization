import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroMonomorphicDiagonal

/-! The genus-zero component bound for arbitrary numbers of ordered marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {n : ℕ}

private theorem exists_mark_label {K : Type} [Field K]
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) {x : ↥X}
    (h : x ∈ markedSet s) : ∃ i, s i (groundPoint K) = x := by
  obtain ⟨i,z,hz⟩ := h
  exact ⟨i, (congrArg (s i) (Subsingleton.elim _ z)).trans hz⟩

/-- Every actual labelled special-point incidence is charged to a marking
or to an actual component through an overlap point. -/
theorem incidence_bound {K : Type} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X))
    [Finite (IrreducibleComponent X)] [Finite ↥(irreducibleComponentOverlap X)]
    (hStable : RationalComponentStable q s) :
    3 * Nat.card (IrreducibleComponent X) ≤ n + Nat.card (Sigma (actualOverlapBranches X)) := by
  classical
  let C := IrreducibleComponent X
  let N := irreducibleComponentOverlap X
  let M := markedSet s
  let I (Z : C) := {x : ↥X // x ∈ Z.val ∧ (x ∈ M ∨ x ∈ N)}
  let : Fintype C := Fintype.ofFinite C
  let : Fintype ↥N := Fintype.ofFinite ↥N
  let label (x : ↥M) : Fin n := (exists_mark_label s x.property).choose
  have hLabel (x : ↥M) : s (label x) (groundPoint K) = x.val :=
    (exists_mark_label s x.property).choose_spec
  let encode (p : Sigma I) : Fin n ⊕ Sigma (actualOverlapBranches X) :=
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
  have hUpper : Nat.card (Sigma I) ≤ n + Nat.card (Sigma (actualOverlapBranches X)) := by
    have h := Nat.card_le_card_of_injective encode hEncode
    simpa [Nat.card_sum] using h
  have hLower : 3 * Nat.card C ≤ Nat.card (Sigma I) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun Z _ => hEach Z)
    simpa [Nat.mul_comm] using h
  exact hLower.trans hUpper

/-- The actual number of irreducible components is bounded by the number of marks
minus two for every rational stable curve. The second inequality controls the branches. -/
theorem component_bound {K : Type} [Field K] [IsReduced X] [Nonempty ↥X]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
    (h : PrestableFieldFibre q 0) (hs : RationalComponentStable q s) :
    Nat.card (IrreducibleComponent X) + 2 ≤ n ∧
    Nat.card (Sigma (actualOverlapExtraBranches X)) + 1 ≤ Nat.card (IrreducibleComponent X) := by
  obtain ⟨hC, hN, hCl⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : Finite ↥(irreducibleComponentOverlap X) := hN.to_subtype
  let x := Classical.choice (inferInstance : Nonempty ↥X)
  have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨Z, hZ, _⟩ := hx
  let : Nonempty (IrreducibleComponent X) := ⟨⟨Z, hZ⟩⟩
  have hB := actualTrinionBranchRankBudget
    (actualRationalComponentDefectGlobalConstants hs)
    (actualRationalComponentDefectGlobalConstants_surjective hs h)
    (actualRationalComponentDefectGlobalConstants_one hs)
    (actualRationalComponentExtraBranchGlobalSections hs hN hCl)
    (actualRationalComponentExtraBranchGlobalSections_injective hs hN hCl)
  have hI := incidence_bound q s hs
  have hE := actualOverlap_incidence_le_twice_extra (X := X)
  omega

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
