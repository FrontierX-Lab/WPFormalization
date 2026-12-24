import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechSplitRemainder

/-! An idempotent preserving the actual common Laurent tail leaves
a finite-projective complementary two-open model on its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

variable {R T A B : Type} [CommRing R]
  [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
  [Module R T] [Module R A] [Module R B]

private abbrev fst {C D : Type} [AddCommGroup C] [AddCommGroup D] [Module R C] [Module R D] :=
  LinearMap.fst R C D
private abbrev snd {C D : Type} [AddCommGroup C] [AddCommGroup D] [Module R C] [Module R D] :=
  LinearMap.snd R C D
private abbrev inr {C D : Type} [AddCommGroup C] [AddCommGroup D] [Module R C] [Module R D] :=
  LinearMap.inr R C D

private theorem idempotent_fixed {C : Type} [AddCommGroup C] [Module R C]
    (e : C →ₗ[R] C) (he : e.comp e = e) (x : e.range) : e x = x := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact LinearMap.congr_fun he y

private theorem range_projective_finite {C : Type} [AddCommGroup C] [Module R C]
    (e : C →ₗ[R] C) (he : e.comp e = e) [Module.Finite R C] [Module.Projective R C] :
    Module.Finite R e.range ∧ Module.Projective R e.range := by
  have hSurj : Function.Surjective e.rangeRestrict := by
    intro x
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, Subtype.ext hy⟩
  refine ⟨Module.Finite.of_surjective e.rangeRestrict hSurj, ?_⟩
  exact Module.Projective.of_split e.range.subtype e.rangeRestrict (LinearMap.ext fun x =>
    Subtype.ext (idempotent_fixed e he x))

variable (P : T →ₗ[R] T) (E : (T × A) →ₗ[R] T × A)

private abbrev reducedIdempotent := ((snd (R := R) (C := T) (D := A)).comp E).comp
  (inr (R := R) (C := T) (D := A))

private theorem block_apply (hE : ∀ t, E (t, 0) = (P t, 0)) (x : T × A) :
    E x = (P x.1 + (E (0, x.2)).1, reducedIdempotent E x.2) := by
  rw [show x = (x.1, 0) + (0, x.2) from Prod.ext (by simp) (by simp),
    map_add, hE]
  exact Prod.ext (by simp) (by simp)

private theorem reducedIdempotent_sq
    (hE : ∀ t, E (t, 0) = (P t, 0)) (hI : E.comp E = E) :
    (reducedIdempotent E).comp (reducedIdempotent E) = reducedIdempotent E := by
  ext x
  change (E (0, (E (0, x)).2)).2 = (E (0, x)).2
  have h := congrArg Prod.snd (LinearMap.congr_fun hI (0, x))
  change (E (E (0, x))).2 = _ at h
  rwa [block_apply P E hE (E (0, x))] at h

private theorem offDiagonal_zero_after_projection
    (hE : ∀ t, E (t, 0) = (P t, 0)) (hI : E.comp E = E)
    (x : (reducedIdempotent E).range) : P (E (0, x.val)).1 = 0 := by
  have h := congrArg Prod.fst (LinearMap.congr_fun hI (0, x.val))
  change (E (E (0, x.val))).1 = _ at h
  rw [block_apply P E hE, show (E (0, x.val)).2 = x.val from
    idempotent_fixed (reducedIdempotent E) (reducedIdempotent_sq P E hE hI) x] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

private def invariantTailImageEquiv
    (hP : P.comp P = P) (hE : ∀ t, E (t, 0) = (P t, 0)) (hI : E.comp E = E) :
    E.range ≃ₗ[R] P.range × (reducedIdempotent E).range where
  toFun x :=
    (⟨P x.val.1, ⟨x.val.1, rfl⟩⟩,
      ⟨x.val.2, x.val.2, by
        have h := congrArg Prod.snd (idempotent_fixed E hI x)
        rwa [block_apply P E hE] at h⟩)
  invFun x := ⟨(x.1.val, 0) + E (0, x.2.val), (x.1.val, x.2.val), by
    calc
      _ = E ((x.1.val, 0) + (0, x.2.val)) := by congr 1; simp
      _ = _ := by rw [map_add, hE, idempotent_fixed P hP x.1]⟩
  left_inv x := Subtype.ext (by
    change (P x.val.1, 0) + E (0, x.val.2) = x.val
    calc
      _ = E x.val := by
        calc
          _ = (P x.val.1 + (E (0, x.val.2)).1, reducedIdempotent E x.val.2) := by
            exact Prod.ext rfl (zero_add _)
          _ = _ := (block_apply P E hE x.val).symm
      _ = x.val := idempotent_fixed E hI x)
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · change P (x.1.val + (E (0, x.2.val)).1) = x.1.val
      rw [map_add, idempotent_fixed P hP x.1,
        offDiagonal_zero_after_projection P E hE hI x.2, add_zero]
    · change 0 + reducedIdempotent E x.2.val = x.2.val
      rw [zero_add, idempotent_fixed (reducedIdempotent E) (reducedIdempotent_sq P E hE hI) x.2]
  map_add' x y := Prod.ext (Subtype.ext (P.map_add _ _)) (Subtype.ext rfl)
  map_smul' r x := Prod.ext (Subtype.ext (P.map_smul _ _)) (Subtype.ext rfl)

variable {C D : Type} [AddCommGroup C] [AddCommGroup D] [Module R C] [Module R D]

/-- The original difference restricted to the images of two commuting
projectors. -/
def actualInvariantCechRangeMap (d : C →ₗ[R] D) (EC : C →ₗ[R] C) (ED : D →ₗ[R] D)
    (h : d.comp EC = ED.comp d) : EC.range →ₗ[R] ED.range :=
  (d.comp EC.range.subtype).codRestrict ED.range fun x => by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨d y, ?_⟩
    change ED (d y) = d (x : C)
    rw [← hy]
    exact (LinearMap.congr_fun h y).symm

/-- Changing coordinates by an exact linear equivalence carries the
original projector image to the corresponding conjugate image. -/
def actualInvariantCechRangeEquiv (e : C ≃ₗ[R] D) (P : C →ₗ[R] C) (Q : D →ₗ[R] D)
    (h : e.toLinearMap.comp P = Q.comp e.toLinearMap) : P.range ≃ₗ[R] Q.range :=
  LinearEquiv.ofLinearMap (actualInvariantCechRangeMap e.toLinearMap P Q h)
    (actualInvariantCechRangeMap e.symm.toLinearMap Q P (by
      ext y
      change e.symm (Q y) = P (e.symm y)
      apply e.injective
      rw [e.apply_symm_apply]
      have h₀ := LinearMap.congr_fun h (e.symm y)
      simpa using h₀.symm))
    (by ext y; exact e.apply_symm_apply y.val)
    (by ext x; exact e.symm_apply_apply x.val)

/-- The image of the actual invariant two-coordinate difference
again has a finite projective remainder, without requiring its chart
lattices themselves to be free. -/
theorem actualInvariantTwoOpenDifference_finiteProjectiveModel
    [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B]
    (d : A →ₗ[R] B) (P : T →ₗ[R] T) (hP : P.comp P = P)
    (EA : (T × A) →ₗ[R] T × A) (EB : (T × B) →ₗ[R] T × B)
    (hEA : ∀ t, EA (t, 0) = (P t, 0)) (hEB : ∀ t, EB (t, 0) = (P t, 0))
    (hIA : EA.comp EA = EA) (hIB : EB.comp EB = EB)
    (h : (LinearMap.id.prodMap d).comp EA = EB.comp (LinearMap.id.prodMap d)) :
    ∃ (A' : Submodule R A) (B' : Submodule R B),
      Module.Finite R A' ∧ Module.Projective R A' ∧ Module.Finite R B' ∧
      Module.Projective R B' ∧
      ∃ (D : A' →ₗ[R] B') (e₀ : EA.range ≃ₗ[R] P.range × A')
        (e₁ : EB.range ≃ₗ[R] P.range × B'), ∀ x,
          e₁ (actualInvariantCechRangeMap (LinearMap.id.prodMap d) EA EB h x) =
            (LinearMap.id.prodMap D) (e₀ x) := by
  let a := reducedIdempotent EA
  let b := reducedIdempotent EB
  have hA : a.comp a = a := reducedIdempotent_sq P EA hEA hIA
  have hB : b.comp b = b := reducedIdempotent_sq P EB hEB hIB
  have hd : d.comp a = b.comp d := by
    ext x
    exact congrArg Prod.snd (LinearMap.congr_fun h (0, x))
  obtain ⟨hAfinite, hAproj⟩ := range_projective_finite a hA
  obtain ⟨hBfinite, hBproj⟩ := range_projective_finite b hB
  let D := (d.comp a.range.subtype).codRestrict b.range fun x => by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨d y, ?_⟩
    change b (d y) = d (x : A)
    rw [← hy]
    exact (LinearMap.congr_fun hd y).symm
  refine ⟨a.range, b.range, hAfinite, hAproj, hBfinite, hBproj, D,
    invariantTailImageEquiv P EA hP hEA hIA, invariantTailImageEquiv P EB hP hEB hIB, ?_⟩
  intro x
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

end WP.AlgebraicGeometry
