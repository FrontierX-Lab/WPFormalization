import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneColumnMatrix

/-! Matrices of marked isomorphisms on powers of the relative logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T : Type} [CommRing R] [CommRing T] {g n d r s t : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

private theorem id_of_inj {A : Type} [CommRing A] (f : A →+* A)
    (hi : Function.Injective f) (he : f.comp f = f) : f = RingHom.id A :=
  RingHom.ext fun x => hi (RingHom.congr_fun he x)

theorem forward_id (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    forward (Iso.refl F) = RingHom.id (ringOf F) := by
  apply id_of_inj _ (forward_injective _)
  rw [forward_comp, Iso.refl_trans]

namespace SectionBasis

variable (x : SectionBasis F d r) (y : SectionBasis G d s) (z : SectionBasis H d t)

private theorem size_eq [Nontrivial R] {A : Type} [CommRing A] [Algebra R A]
    {u : Fin r → A} {v : Fin s → A} (hu : LinearIndependent R u) (hv : LinearIndependent R v)
    (h : Submodule.span R (Set.range u) = Submodule.span R (Set.range v)) : r = s := by
  have hl := finrank_span_eq_card hu
  have hr := finrank_span_eq_card hv
  rw [h, Fintype.card_fin] at hl
  rw [Fintype.card_fin] at hr
  exact hl.symm.trans hr

include x y in
theorem length_eq [Nontrivial R] (a : F ≅ G) : r = s := by
  exact size_eq (x.move a).independent y.independent
    ((x.move a).span.trans y.span.symm)

theorem exists_matrix (a : F ≅ G) :
    ∃ M : Matrix (Fin s) (Fin r) R, Records x.val y.val (forward a) M := by
  apply exists_records
  intro j
  rw [y.span, forward_mem]
  exact x.mem j

def matrix (a : F ≅ G) := (x.exists_matrix y a).choose

theorem records (a : F ≅ G) : Records x.val y.val (forward a) (x.matrix y a) :=
  (x.exists_matrix y a).choose_spec

private theorem id_record {A : Type} [CommRing A] [Algebra R A] {u : Fin r → A}
    {M : Matrix (Fin r) (Fin r) R} {e : A →+* A} (h : Records u u e M)
    (he : e = RingHom.id A) (hu : LinearIndependent R u) : M = 1 := by
  rw [he] at h
  exact h.unique (Records.identity _) hu

private theorem mul_record {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] {u : Fin r → A} {v : Fin s → B} {w : Fin t → C}
    {M : Matrix (Fin s) (Fin r) R} {N : Matrix (Fin t) (Fin s) R}
    {P : Matrix (Fin t) (Fin r) R} {e : A →+* B} {f : B →+* C} {b : A →+* C}
    (hM : Records u v e M) (hN : Records v w f N) (hP : Records u w b P)
    (he : f.comp e = b) (φ : B ≃ₐ[R] C) (hφ : φ.toRingEquiv.toRingHom = f)
    (hw : LinearIndependent R w) : P = N * M := by
  rw [← he] at hP
  have hf : ∀ c, f (algebraMap R B c) = algebraMap R C c := by
    rw [← hφ]
    exact φ.commutes
  exact hP.unique (hM.comp hN hf) hw

theorem matrix_id : x.matrix x (Iso.refl F) = 1 := by
  exact id_record (x.records x (Iso.refl F)) (forward_id F) x.independent

theorem matrix_comp (a : F ≅ G) (b : G ≅ H) :
    x.matrix z (a ≪≫ b) = y.matrix z b * x.matrix y a := by
  exact mul_record (A := ringOf F) (B := ringOf G) (C := ringOf H)
    (R := R) (u := x.val) (v := y.val) (w := z.val)
    (M := x.matrix y a) (N := y.matrix z b) (P := x.matrix z (a ≪≫ b))
    (e := forward a) (f := forward b) (b := forward (a ≪≫ b))
    (x.records y a) (y.records z b) (x.records z (a ≪≫ b))
    (forward_comp a b) (marked b) (marked_map b) z.independent

end SectionBasis

end WP.AlgebraicGeometry.MarkedCurves.Deligne
