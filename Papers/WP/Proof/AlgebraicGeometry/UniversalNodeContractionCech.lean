import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionOverlapBasis

/-! Exactness on the actual two affine charts and their Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private theorem repr_of_diagonal {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    [Module B M] [Module B N] (b : Module.Basis ℤ B M) (c : Module.Basis ℤ B N)
    (f : M →ₗ[B] N) (s : ℤ → B) (hf : ∀ e, f (b e) = s e • c e) (x : M) (d : ℤ) :
    c.repr (f x) d = s d * b.repr x d := by
  classical
  have h : (c.coord d).comp f = s d • b.coord d := by
    apply b.ext
    intro e
    change c.repr (f (b e)) d = s d * b.repr (b e) d
    rw [hf, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases he : e = d
    · subst e
      simp
    · simp [he]
  exact DFunLike.congr_fun h x

private abbrev originalBasis := NodeLaurent.nodeBasis B (u * v)
private abbrev leftBasis := NodeLaurent.nodeBasis B v
private abbrev rightBasis := NodeLaurent.nodeBasis B u
private abbrev overlapBasis := (AddMonoidAlgebra.basis ℤ B :
  Module.Basis ℤ B (LaurentPolynomial B))

private theorem contractionCoefficients (l : LeftChart v) (r : RightChart u)
    (a : OriginalRing u v) (d : ℤ) :
    (leftBasis v).repr (contractLeft u v a) d =
      contractionLeftScale u d * (originalBasis u v).repr a d ∧
    (rightBasis u).repr (contractRight u v a) d =
      contractionRightScale v d * (originalBasis u v).repr a d ∧
    overlapBasis.repr (leftOverlap v l) d =
      contractionRightScale v d * (leftBasis v).repr l d ∧
    overlapBasis.repr (rightOverlap u r) d =
      contractionLeftScale u d * (rightBasis u).repr r d :=
  ⟨repr_of_diagonal _ _ (contractLeft u v).toLinearMap _ (contractionLeft_basis u v) a d,
   repr_of_diagonal _ _ (contractRight u v).toLinearMap _ (contractionRight_basis u v) a d,
   repr_of_diagonal _ _ (leftOverlap v).toLinearMap _ (contractionLeftOverlap_basis v) l d,
   repr_of_diagonal _ _ (rightOverlap u).toLinearMap _ (contractionRightOverlap_basis u) r d⟩

private def compatibleSectionLift (l : LeftChart v) (r : RightChart u) : OriginalRing u v := by
  classical
  exact (originalBasis u v).repr.symm
    (((rightBasis u).repr r).filter (fun d => 0 ≤ d) + ((leftBasis v).repr l).filter (fun d => d < 0))

private theorem compatibleSectionLift_repr (l : LeftChart v) (r : RightChart u) (d : ℤ) :
    (originalBasis u v).repr (compatibleSectionLift u v l r) d =
      if 0 ≤ d then (rightBasis u).repr r d else (leftBasis v).repr l d := by
  classical
  dsimp only [compatibleSectionLift]
  rw [LinearEquiv.apply_symm_apply, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : 0 ≤ d
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Compatible regular functions on the two affine expansion charts descend uniquely
to an actual regular function on the original affine node. -/
theorem contraction_glue_regularFunctions (l : LeftChart v) (r : RightChart u)
    (h : leftOverlap v l = rightOverlap u r) :
    ∃! a : OriginalRing u v, contractLeft u v a = l ∧ contractRight u v a = r := by
  let a := compatibleSectionLift u v l r
  have hl (d : ℤ) := (contractionCoefficients u v l r a d).1
  have hr (d : ℤ) := (contractionCoefficients u v l r a d).2.1
  have he (d : ℤ) :
      contractionRightScale v d * (leftBasis v).repr l d =
        contractionLeftScale u d * (rightBasis u).repr r d :=
    (contractionCoefficients u v l r a d).2.2.1.symm.trans
      ((congrArg (fun x => overlapBasis.repr x d) h).trans (contractionCoefficients u v l r a d).2.2.2)
  have hL : contractLeft u v a = l := by
    apply (leftBasis v).repr.injective
    ext d
    change (leftBasis v).repr (contractLeft u v a) d = _
    rw [hl, compatibleSectionLift_repr]
    cases d with
    | ofNat n =>
      have hd : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
      rw [ite_eq_left hd]
      have hScale : contractionRightScale v (Int.ofNat n) = 1 := rfl
      simpa only [hScale, one_mul] using (he (Int.ofNat n)).symm
    | negSucc n =>
      have hd : ¬0 ≤ Int.negSucc n := by omega
      rw [ite_eq_right hd, contractionLeftScale, one_mul]
  have hR : contractRight u v a = r := by
    apply (rightBasis u).repr.injective
    ext d
    change (rightBasis u).repr (contractRight u v a) d = _
    rw [hr, compatibleSectionLift_repr]
    cases d with
    | ofNat n =>
      have hd : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
      rw [ite_eq_left hd, contractionRightScale, one_mul]
    | negSucc n =>
      have hd : ¬0 ≤ Int.negSucc n := by omega
      rw [ite_eq_right hd]
      simpa only [contractionLeftScale, one_mul] using he (Int.negSucc n)
  refine ⟨a, ⟨hL, hR⟩, ?_⟩
  intro b hb
  apply (originalBasis u v).repr.injective
  ext d
  change (originalBasis u v).repr b d = (originalBasis u v).repr a d
  cases d with
  | ofNat n =>
    have h₁ := (contractionCoefficients u v l r b (n : ℤ)).2.1
    have h₂ := hr (n : ℤ)
    have hScale : contractionRightScale v (n : ℤ) = 1 := rfl
    rw [hb.2, hScale, one_mul] at h₁
    rw [hR, hScale, one_mul] at h₂
    exact h₁.symm.trans h₂
  | negSucc n =>
    have h₁ := (contractionCoefficients u v l r b (Int.negSucc n)).1
    have h₂ := hl (Int.negSucc n)
    rw [hb.1, contractionLeftScale, one_mul] at h₁
    rw [hL, contractionLeftScale, one_mul] at h₂
    exact h₁.symm.trans h₂

/-- The actual first Čech differential for the two expansion charts and their Laurent overlap. -/
def contractionCechDifferential : LeftChart v × RightChart u →ₗ[B] LaurentPolynomial B :=
  (leftOverlap v).toLinearMap.comp (LinearMap.fst B (LeftChart v) (RightChart u)) -
    (rightOverlap u).toLinearMap.comp (LinearMap.snd B (LeftChart v) (RightChart u))

/-- Every regular Laurent function on the overlap is a difference of regular chart functions. -/
theorem contractionCechDifferential_surjective :
    Function.Surjective (contractionCechDifferential u v) := by
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff, ← (overlapBasis (B := B)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨d, rfl⟩
  cases d with
  | ofNat n =>
    refine ⟨(leftBasis v (n : ℤ), 0), ?_⟩
    change leftOverlap v (leftBasis v (n : ℤ)) - rightOverlap u 0 = _
    have hScale : contractionRightScale v (n : ℤ) = 1 := rfl
    rw [map_zero, sub_zero, contractionLeftOverlap_basis, hScale, one_smul]
    rfl
  | negSucc n =>
    refine ⟨(0, -rightBasis u (Int.negSucc n)), ?_⟩
    change leftOverlap v 0 - rightOverlap u (-rightBasis u (Int.negSucc n)) = _
    rw [map_zero, map_neg, sub_neg_eq_add, zero_add, contractionRightOverlap_basis,
      contractionLeftScale, one_smul]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
