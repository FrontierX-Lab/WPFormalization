import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.RingTheory.FinitePresentation

/-! Every finite type affine scheme is an affine transition limit of finite presentations
obtained by imposing finitely many relations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.FiniteRelations

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A split quotient of a finitely presented algebra is finitely presented. -/
theorem finitePresentation_of_split [Algebra.FinitePresentation R A]
    (f : A →ₐ[R] B) (s : B →ₐ[R] A) (hs : ∀ y, f (s y) = y) :
    Algebra.FinitePresentation R B := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := R) (A := A)
  let d (x : A) := x - s (f x)
  let I := Ideal.span (d '' (t : Set A))
  let q := Ideal.Quotient.mkₐ R I
  have hq : q = q.comp (s.comp f) := by
    apply AlgHom.ext_of_adjoin_eq_top ht
    intro x hx
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_image_of_mem d hx))
  have hI : I = RingHom.ker f.toRingHom := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨x, _, rfl⟩
      change f (x - s (f x)) = 0
      rw [map_sub, hs, sub_self]
    intro x hx
    change f x = 0 at hx
    have h : q x = q (s (f x)) := DFunLike.congr_fun hq x
    rw [hx, map_zero, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  apply Algebra.FinitePresentation.of_surjective (f := f) (fun y => ⟨s y, hs y⟩)
  rw [← hI]
  exact Submodule.fg_span (t.finite_toSet.image d)

variable (f : A →ₐ[R] B)

/-- Finite lists of equations already imposed. -/
abbrev Index := Finset ↥(RingHom.ker f.toRingHom)

def relations (i : Index f) : Ideal A :=
  Ideal.span (Subtype.val '' (i : Set ↥(RingHom.ker f.toRingHom)))

theorem relations_mono {i j : Index f} (h : i ≤ j) : relations f i ≤ relations f j :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem relations_le (i : Index f) : relations f i ≤ RingHom.ker f.toRingHom :=
  Ideal.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.property)

/-- The quotient by the chosen finite set of relations. -/
abbrev Stage (i : Index f) := A ⧸ relations f i

theorem stage_presentation [Algebra.FinitePresentation R A] (i : Index f) :
    Algebra.FinitePresentation R (Stage f i) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (i.finite_toSet.image Subtype.val))

def evaluation (i : Index f) : Stage f i →ₐ[R] B :=
  Ideal.Quotient.liftₐ (relations f i) f (fun _ hx => relations_le f i hx)

theorem evaluation_mk (i : Index f) (x : A) :
    evaluation f i (Ideal.Quotient.mk (relations f i) x) = f x := rfl

def changeStage {i j : Index f} (h : i ⟶ j) : Stage f i →+* Stage f j :=
  Ideal.Quotient.factor (relations_mono f (leOfHom h))

theorem changeStage_mk {i j : Index f} (h : i ⟶ j) (x : A) :
    changeStage f h (Ideal.Quotient.mk (relations f i) x) =
      Ideal.Quotient.mk (relations f j) x := rfl

def diagram : Index f ⥤ CommRingCat.{0} where
  obj i := CommRingCat.of (Stage f i)
  map h := CommRingCat.ofHom (changeStage f h)
  map_id i := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp {i j k} h e := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

def cocone : Cocone (diagram f) where
  pt := CommRingCat.of B
  ι := {
    app := fun i => CommRingCat.ofHom (evaluation f i).toRingHom
    naturality := by
      intro i j h
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl }

private def read (c : Cocone (diagram f)) : A →+* c.pt :=
  (c.ι.app ∅).hom.comp (Ideal.Quotient.mk (relations f ∅))

private theorem read_apply (c : Cocone (diagram f)) (i : Index f) (x : A) :
    read f c x = c.ι.app i (Ideal.Quotient.mk (relations f i) x) := by
  let h : (∅ : Index f) ⟶ i := homOfLE (Finset.empty_subset i)
  have e := c.w h
  exact (ConcreteCategory.congr_hom e (Ideal.Quotient.mk (relations f ∅) x)).symm

private theorem read_ker (c : Cocone (diagram f)) :
    RingHom.ker f.toRingHom ≤ RingHom.ker (read f c) := by
  intro x hx
  let a : ↥(RingHom.ker f.toRingHom) := ⟨x, hx⟩
  let i : Index f := {a}
  have he : x ∈ relations f i := Ideal.subset_span ⟨a, Finset.mem_singleton_self _, rfl⟩
  change read f c x = 0
  rw [read_apply f c i, Ideal.Quotient.eq_zero_iff_mem.mpr he, map_zero]

/-- The colimit recovers the original quotient, without Noetherian hypotheses. -/
def coconeIsColimit (hf : Function.Surjective f) : IsColimit (cocone f) := by
  let d (c : Cocone (diagram f)) : B →+* c.pt :=
    RingHom.liftOfSurjective f.toRingHom hf ⟨read f c, read_ker f c⟩
  refine {
    desc := fun c => CommRingCat.ofHom (d c)
    fac := ?_
    uniq := ?_ }
  · intro c i
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (show Stage f i from x)
    change d c (f a) = _
    exact (RingHom.liftOfSurjective_comp_apply f.toRingHom hf
      ⟨read f c, read_ker f c⟩ a).trans (read_apply f c i a)
  intro c m hm
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := hf x
  exact (ConcreteCategory.congr_hom (hm ∅) (Ideal.Quotient.mk (relations f ∅) a)).trans
    (RingHom.liftOfSurjective_comp_apply f.toRingHom hf
      ⟨read f c, read_ker f c⟩ a).symm

end WP.AlgebraicGeometry.FiniteRelations
