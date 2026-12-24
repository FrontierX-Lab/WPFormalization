import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingGrading

/-! Section maps in a shared cover with coefficients allowed to vanish. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open scoped DirectSum
open Opposite TopologicalSpace

namespace Coefficients

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u v : ∀ i j, Γ(X, O i ⊓ O j)) (c : ∀ i, Γ(X, O i))

private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "NewGrade" => actualZariskiLinePowerSections O v

private abbrev res₁ (i j : ι) : Γ(X, O i) →+* Γ(X, O i ⊓ O j) := res inf_le_left
private abbrev res₂ (i j : ι) : Γ(X, O j) →+* Γ(X, O i ⊓ O j) := res inf_le_right

private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)

private abbrev winLeft (i j : ι) : Γ(X, window O i) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_left)

private abbrev winRight (i j : ι) : Γ(X, window O j) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_right)

private abbrev pairRestrict (i j : ι) : Γ(X, O i ⊓ O j) →+* Γ(X, overlap O i j) :=
  res inf_le_right

private abbrev windowRestrict (i : ι) : Γ(X, O i) →+* Γ(X, window O i) :=
  res inf_le_right

private theorem winLeft_window (i j : ι) (x : Γ(X, O i)) :
    winLeft O i j (windowRestrict O i x) = pairRestrict O i j (res₁ O i j x) := by
  change (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x) =
    (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

private theorem winRight_window (i j : ι) (x : Γ(X, O j)) :
    winRight O i j (windowRestrict O j x) = pairRestrict O i j (res₂ O i j x) := by
  change (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x) =
    (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

variable (h : ∀ i j, res₁ O i j (c i : Γ(X, O i)) * u i j =
  v i j * res₂ O i j (c j : Γ(X, O j)))

/-- The map on each power multiplies coordinates by powers of the local coefficient. -/
def powerMap (n : ℕ) : Grade n →+ NewGrade n where
  toFun a := ⟨fun i => windowRestrict O i (c i : Γ(X, O i)) ^ n * a.val i, by
    intro i j
    change winLeft O i j (windowRestrict O i (c i : Γ(X, O i)) ^ n * a.val i) =
      pairRestrict O i j (v i j ^ n) *
        winRight O i j (windowRestrict O j (c j : Γ(X, O j)) ^ n * a.val j)
    have ha : winLeft O i j (a.val i) = pairRestrict O i j (u i j ^ n) * winRight O i j (a.val j) :=
      a.property i j
    have hh := congrArg (pairRestrict O i j) (congrArg (fun x : Γ(X, O i ⊓ O j) => x ^ n) (h i j))
    simp only [map_mul, map_pow, mul_pow] at hh
    rw [map_mul, map_mul, ha]
    simp only [map_pow, winLeft_window, winRight_window]
    rw [← mul_assoc, hh, mul_assoc]⟩
  map_zero' := Subtype.ext (funext fun _ => mul_zero _)
  map_add' a b := Subtype.ext (funext fun _ => mul_add _ _ _)

/-- The actual frame change respects multiplication of original powers. -/
theorem powerMap_mul {m n : ℕ} (a : Grade m) (b : Grade n) :
    powerMap O u v c h (m + n)
        (actualZariskiLinePowerSections_mul O u a b) =
      actualZariskiLinePowerSections_mul O v
        (powerMap O u v c h m a)
        (powerMap O u v c h n b) := by
  apply Subtype.ext
  funext i
  change windowRestrict O i (c i : Γ(X, O i)) ^ (m + n) * (a.val i * b.val i) =
    (windowRestrict O i (c i : Γ(X, O i)) ^ m * a.val i) *
      (windowRestrict O i (c i : Γ(X, O i)) ^ n * b.val i)
  rw [pow_add]
  ac_rfl

/-- The local coefficients induce a ring homomorphism in all degrees. -/
def ringMap :
    actualZariskiLineSectionRing O u →+* actualZariskiLineSectionRing O v :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of NewGrade n).comp
      (powerMap O u v c h n))
    (congrArg (DirectSum.of NewGrade 0) <| Subtype.ext <| funext fun i => by
      change windowRestrict O i (c i : Γ(X, O i)) ^ 0 * (↑(1 : ℤ) : Γ(X, window O i)) =
        (↑(1 : ℤ) : Γ(X, window O i))
      rw [pow_zero, one_mul]) (fun a b => by
      change DirectSum.of NewGrade _ (powerMap O u v c h _
        (actualZariskiLinePowerSections_mul O u a b)) =
        DirectSum.of NewGrade _ (powerMap O u v c h _ a) *
          DirectSum.of NewGrade _ (powerMap O u v c h _ b)
      rw [powerMap_mul]
      exact (actualZariskiLineSectionRing_of_mul_of O v _ _).symm)

/-- The map preserves the original homogeneous inclusions. -/
theorem ringMap_of (n : ℕ) (a : Grade n) :
    ringMap O u v c h (DirectSum.of Grade n a) =
      DirectSum.of NewGrade n (powerMap O u v c h n a) :=
  DirectSum.toSemiring_of _ _ _ n a

theorem ringMap_scalar (r : Γ(X, ⊤)) :
    ringMap O u v c h
        (actualZariskiLineSectionRing_structureMap O u r) =
      actualZariskiLineSectionRing_structureMap O v r := by
  change ringMap O u v c h (DirectSum.of Grade 0 _) =
    DirectSum.of NewGrade 0 _
  rw [ringMap_of]
  apply congrArg (DirectSum.of NewGrade 0)
  apply Subtype.ext
  funext i
  change windowRestrict O i (c i : Γ(X, O i)) ^ (0 : ℕ) *
      res (inf_le_left : window O i ≤ ⊤) r = res (inf_le_left : window O i ≤ ⊤) r
  rw [pow_zero, one_mul]


/-- The induced map fixes the full degree-zero scalar ring. -/
def algebraMapOf :
    actualZariskiLineSectionRing O u →ₐ[Γ(X, ⊤)] actualZariskiLineSectionRing O v where
  __ := ringMap O u v c h
  commutes' := ringMap_scalar O u v c h

theorem ringMap_mem (n : ℕ) {x : actualZariskiLineSectionRing O u}
    (hx : x ∈ actualZariskiLineSectionRing_grade O u n) :
    ringMap O u v c h x ∈
      actualZariskiLineSectionRing_grade O v n := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨powerMap O u v c h n a,
    (ringMap_of O u v c h n a).symm⟩


end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
