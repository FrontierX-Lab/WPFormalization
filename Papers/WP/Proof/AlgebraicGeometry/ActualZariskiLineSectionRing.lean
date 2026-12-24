import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineUnitGluing
import Mathlib.Algebra.DirectSum.Ring

/-! The graded section ring of the actual glued line and its powers.
On each original open chart multiplication is the literal multiplication
of structure-sheaf coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

/-- The global sections of the actual line whose transition is the given power. -/
abbrev actualZariskiLinePowerSections (n : ℕ) : Type :=
  Γ(actualZariskiGluedLine O (fun i j => u i j ^ n), (⊤ : X.Opens))

local notation "Grade" => actualZariskiLinePowerSections O u

private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i

private abbrev resLeft (i j : ι) : Γ(X, window O i) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_left)

private abbrev resRight (i j : ι) : Γ(X, window O j) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_right)

private abbrev coefficient {n : ℕ} (a : Grade n) (i : ι) : Γ(X, window O i) :=
  a.val i

private abbrev unitRestriction (i j : ι) : Γ(X, overlap O i j) :=
  res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j)

private theorem sectionEquation {n : ℕ} (a : Grade n) (i j : ι) :
    resLeft O i j (coefficient O u a i) =
      unitRestriction O u i j ^ n * resRight O i j (coefficient O u a j) := by
  have h := a.property i j
  change resLeft O i j (coefficient O u a i) =
    res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j ^ n) *
      resRight O i j (coefficient O u a j) at h
  simpa only [map_pow] using h

private theorem sectionExt {n : ℕ} {a b : Grade n}
    (h : ∀ i, coefficient O u a i = coefficient O u b i) : a = b :=
  Subtype.ext (funext h)

/-- Multiplication of two actual sections of the prescribed powers is
the section of the sum power with the original componentwise coefficients. -/
def actualZariskiLinePowerSections_mul {m n : ℕ} (a : Grade m) (b : Grade n) : Grade (m + n) :=
  ⟨fun i => coefficient O u a i * coefficient O u b i, by
    intro i j
    change resLeft O i j (coefficient O u a i * coefficient O u b i) =
      res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j ^ (m + n)) *
        resRight O i j (coefficient O u a j * coefficient O u b j)
    rw [map_mul, map_mul, map_pow, sectionEquation, sectionEquation, pow_add]
    ac_rfl⟩

/-- Each window reads the actual product of the original coefficients. -/
theorem actualZariskiLinePowerSections_mul_coefficient {m n : ℕ}
    (a : Grade m) (b : Grade n) (i : ι) :
    coefficient O u (actualZariskiLinePowerSections_mul O u a b) i =
      coefficient O u a i * coefficient O u b i := rfl

private def gradeZeroInt (z : ℤ) : Grade 0 :=
  ⟨fun _ => z, by
    intro i j
    change resLeft O i j (z : Γ(X, window O i)) =
      res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j ^ 0) *
        resRight O i j (z : Γ(X, window O j))
    simp only [pow_zero, map_one, one_mul, map_intCast]⟩

private def gradeZeroNat (n : ℕ) : Grade 0 := gradeZeroInt O u n

private instance : GradedMonoid.GOne Grade where
  one := gradeZeroInt O u 1

private instance : GradedMonoid.GMul Grade where
  mul := actualZariskiLinePowerSections_mul O u

private theorem gradedSectionExt {a b : GradedMonoid Grade} (h : a.fst = b.fst)
    (e : ∀ i, coefficient O u a.snd i = coefficient O u b.snd i) : a = b := by
  rcases a with ⟨m,a⟩
  rcases b with ⟨n,b⟩
  cases h
  exact congrArg (GradedMonoid.mk m) (sectionExt O u e)

private instance : DirectSum.GCommRing Grade where
  one_mul a := gradedSectionExt O u (zero_add _) fun i => by
    change (↑(1 : ℤ) : Γ(X, window O i)) * coefficient O u a.snd i = _
    rw [Int.cast_one, one_mul]
  mul_one a := gradedSectionExt O u (add_zero _) fun i => by
    change coefficient O u a.snd i * (↑(1 : ℤ) : Γ(X, window O i)) = _
    rw [Int.cast_one, mul_one]
  mul_assoc a b c := gradedSectionExt O u (add_assoc _ _ _) fun _ => mul_assoc _ _ _
  mul_comm a b := gradedSectionExt O u (add_comm _ _) fun _ => mul_comm _ _
  mul_zero a := sectionExt O u fun _ => mul_zero _
  zero_mul a := sectionExt O u fun _ => zero_mul _
  mul_add a b c := sectionExt O u fun _ => mul_add _ _ _
  add_mul a b c := sectionExt O u fun _ => add_mul _ _ _
  natCast := gradeZeroNat O u
  natCast_zero := sectionExt O u fun _ => Int.cast_zero
  natCast_succ n := sectionExt O u fun i => by
    change (↑((n + 1 : ℕ) : ℤ) : Γ(X, window O i)) =
      (↑(n : ℤ) : Γ(X, window O i)) + (↑(1 : ℤ) : Γ(X, window O i))
    simp
  intCast := gradeZeroInt O u
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat n := sectionExt O u fun _ => by
    change (↑(Int.negSucc n) : Γ(X, window O _)) =
      -(↑((n + 1 : ℕ) : ℤ) : Γ(X, window O _))
    simp [Int.negSucc_eq]

/-- The actual graded section ring of all nonnegative powers of the line. -/
def actualZariskiLineSectionRing := ⨁ n : ℕ, Grade n

instance : CommRing (actualZariskiLineSectionRing O u) :=
  inferInstanceAs (CommRing (⨁ n : ℕ, Grade n))

@[simp]
private theorem res_res {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(X, U)) :
    res k (res h a) = res (k.trans h) a := by
  change (X.presheaf.map (homOfLE k).op) ((X.presheaf.map (homOfLE h).op) a) =
    (X.presheaf.map (homOfLE (k.trans h)).op) a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private def gradeZeroFromStructure (a : Γ(X, ⊤)) : Grade 0 :=
  ⟨fun i => res (inf_le_left : window O i ≤ ⊤) a, by
    intro i j
    change resLeft O i j (res (inf_le_left : window O i ≤ ⊤) a) =
      res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j ^ 0) *
        resRight O i j (res (inf_le_left : window O j ≤ ⊤) a)
    simp only [pow_zero, map_one, one_mul, resLeft, resRight, res_res]⟩

private def gradeZeroFromStructureRingHom : Γ(X, ⊤) →+* Grade 0 where
  toFun := gradeZeroFromStructure O u
  map_zero' := sectionExt O u fun _ => map_zero _
  map_one' := sectionExt O u fun i => by
    change res (inf_le_left : window O i ≤ ⊤) 1 = (↑(1 : ℤ) : Γ(X, window O i))
    simp
  map_add' a b := sectionExt O u fun _ => map_add _ a b
  map_mul' a b := sectionExt O u fun _ => map_mul _ a b

/-- The degree-zero structural map of the actual section ring is the
restriction of each original structure-sheaf coefficient to its chart. -/
def actualZariskiLineSectionRing_structureMap : Γ(X, ⊤) →+* actualZariskiLineSectionRing O u :=
  (DirectSum.ofZeroRingHom Grade).comp (gradeZeroFromStructureRingHom O u)

/-- The section ring multiplication on homogeneous sections is the actual
product on each original open chart. -/
theorem actualZariskiLineSectionRing_of_mul_of {m n : ℕ} (a : Grade m) (b : Grade n) :
    (DirectSum.of Grade m a : actualZariskiLineSectionRing O u) * DirectSum.of Grade n b =
      DirectSum.of Grade (m + n) (actualZariskiLinePowerSections_mul O u a b) :=
  DirectSum.of_mul_of a b

/-- Multiplication by an original global function is exactly scalar
multiplication on each actual homogeneous section. -/
theorem actualZariskiLineSectionRing_structureMap_mul_of (r : Γ(X, ⊤)) (n : ℕ) (a : Grade n) :
    @Mul.mul (actualZariskiLineSectionRing O u) _
      (actualZariskiLineSectionRing_structureMap O u r) (DirectSum.of Grade n a) =
      DirectSum.of Grade n (r • a) := by
  have h := actualZariskiLineSectionRing_of_mul_of O u (gradeZeroFromStructure O u r) a
  refine h.trans ?_
  exact DirectSum.of_eq_of_gradedMonoid_eq (gradedSectionExt O u (zero_add n) fun _ => rfl)

/-- For a genuine cover of the original scheme, the degree-zero part of
the section ring is exactly the original ring of global functions. -/
def actualZariskiLineSectionRing_degreeZeroIso (cover : iSup O = ⊤) : Γ(X, ⊤) ≃+* Grade 0 :=
  RingEquiv.ofBijective (gradeZeroFromStructureRingHom O u) <| by
    let W : ι → X.Opens := window O
    have hcover : (⊤ : X.Opens) ≤ iSup W := by
      change (⊤ : X.Opens) ≤ ⨆ i, ⊤ ⊓ O i
      simpa only [top_inf_eq, cover] using (le_rfl : (⊤ : X.Opens) ≤ ⊤)
    constructor
    · intro a b h
      apply X.sheaf.eq_of_locally_eq' W _ (fun i => homOfLE (show W i ≤ ⊤ from le_top)) hcover
      intro i
      exact congrArg (fun s => coefficient O u s i) h
    · intro t
      let a := coefficient O u t
      have compat : TopCat.Presheaf.IsCompatible X.presheaf W a := by
        intro i j
        let r : W i ⊓ W j ≤ overlap O i j := by simp [W, overlap]
        have h := sectionEquation O u t i j
        rw [pow_zero, one_mul] at h
        have hh := congrArg (res r) h
        change res (show W i ⊓ W j ≤ W i from inf_le_left) (a i) =
          res (show W i ⊓ W j ≤ W j from inf_le_right) (a j)
        simpa only [resLeft, resRight, res_res] using hh
      obtain ⟨b, hb, _⟩ := X.sheaf.existsUnique_gluing' W (⊤ : X.Opens)
        (fun i => homOfLE (show W i ≤ ⊤ from le_top)) hcover a compat
      exact ⟨b, sectionExt O u hb⟩


section Pullback

variable {Y : Scheme.{0}} (f : Y ⟶ X)

private abbrev pullbackOpens : ι → Y.Opens := fun i => f ⁻¹ᵁ O i

local notation "O′" => pullbackOpens O f
local notation "u′" => actualZariskiGluedLine_restrictTransition O u f
local notation "Grade′" => actualZariskiLinePowerSections O′ u′

/-- The adjoint coefficient map for the actual pullback of the (n)-th
power acts on every original chart by the structure-sheaf map. -/
def actualZariskiLinePowerSections_pullback (n : ℕ) : Grade n →+ Grade′ n where
  toFun a := ⟨fun i => f.app ((⊤ : X.Opens) ⊓ O i) (coefficient O u a i), by
    intro i j
    let v := fun i j => u i j ^ n
    let b : Γ(actualZariskiGluedLine O′ (actualZariskiGluedLine_restrictTransition O v f),
      f ⁻¹ᵁ (⊤ : X.Opens)) :=
      ((actualZariskiGluedLine_pullbackAdjoint O v f).val.app (op (⊤ : X.Opens))) a
    have hb := b.property i j
    change resLeft O′ i j (b.val i) =
      res (inf_le_right : overlap O′ i j ≤ O′ i ⊓ O′ j)
        (f.app (O i ⊓ O j) (u i j ^ n)) * resRight O′ i j (b.val j) at hb
    rw [map_pow] at hb
    exact hb⟩
  map_zero' := sectionExt O′ u′ fun i => map_zero (f.app ((⊤ : X.Opens) ⊓ O i)).hom
  map_add' a b := sectionExt O′ u′ fun i =>
    map_add (f.app ((⊤ : X.Opens) ⊓ O i)).hom
      (coefficient O u a i) (coefficient O u b i)

/-- Pullback of the actual coefficient section commutes with multiplication
of the powers of the original line. -/
theorem actualZariskiLinePowerSections_pullback_mul {m n : ℕ} (a : Grade m) (b : Grade n) :
    actualZariskiLinePowerSections_pullback O u f (m + n)
        (actualZariskiLinePowerSections_mul O u a b) =
      actualZariskiLinePowerSections_mul O′ u′ (actualZariskiLinePowerSections_pullback O u f m a)
        (actualZariskiLinePowerSections_pullback O u f n b) :=
  sectionExt O′ u′ fun i => map_mul (f.app ((⊤ : X.Opens) ⊓ O i)).hom
    (coefficient O u a i) (coefficient O u b i)

/-- The pullback of the actual section ring respects every homogeneous summand. -/
def actualZariskiLineSectionRing_pullback :
    actualZariskiLineSectionRing O u →+* actualZariskiLineSectionRing O′ u′ :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of Grade′ n).comp (actualZariskiLinePowerSections_pullback O u f n))
    (congrArg (DirectSum.of Grade′ 0) <| sectionExt O′ u′ fun i => by
      change f.app ((⊤ : X.Opens) ⊓ O i) (↑(1 : ℤ)) = (↑(1 : ℤ) : Γ(Y, window O′ i))
      simp only [Int.cast_one, map_one]) (fun a b => by
      change DirectSum.of Grade′ _ (actualZariskiLinePowerSections_pullback O u f _
        (actualZariskiLinePowerSections_mul O u a b)) =
        DirectSum.of Grade′ _ (actualZariskiLinePowerSections_pullback O u f _ a) *
          DirectSum.of Grade′ _ (actualZariskiLinePowerSections_pullback O u f _ b)
      rw [actualZariskiLinePowerSections_pullback_mul]
      exact (actualZariskiLineSectionRing_of_mul_of O′ u′ _ _).symm)

/-- The ring comparison on an actual chosen section is its coefficientwise pullback. -/
theorem actualZariskiLineSectionRing_pullback_of (n : ℕ) (a : Grade n) :
    actualZariskiLineSectionRing_pullback O u f (DirectSum.of Grade n a) =
      DirectSum.of Grade′ n (actualZariskiLinePowerSections_pullback O u f n a) :=
  DirectSum.toSemiring_of _ _ _ n a

/-- The section-ring pullback takes the original degree-zero scalars to
the scalar image of the same actual scheme morphism. -/
theorem actualZariskiLineSectionRing_pullback_structureMap :
    (actualZariskiLineSectionRing_pullback O u f).comp
        (actualZariskiLineSectionRing_structureMap O u) =
      (actualZariskiLineSectionRing_structureMap O′ u′).comp f.appTop.hom := by
  apply RingHom.ext
  intro a
  change actualZariskiLineSectionRing_pullback O u f
      (DirectSum.of Grade 0 (gradeZeroFromStructure O u a)) =
    DirectSum.of Grade′ 0 (gradeZeroFromStructure O′ u′ (f.appTop a))
  rw [actualZariskiLineSectionRing_pullback_of]
  apply congrArg (DirectSum.of Grade′ 0)
  apply sectionExt O′ u′
  intro i
  have h : window O i ≤ (⊤ : X.Opens) := inf_le_left
  change f.app (window O i) (res h a) =
    res (inf_le_left : window O′ i ≤ ⊤) (f.appTop a)
  exact ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a


end Pullback

end WP.AlgebraicGeometry
