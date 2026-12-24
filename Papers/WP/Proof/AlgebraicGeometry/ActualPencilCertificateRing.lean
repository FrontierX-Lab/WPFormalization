import Papers.WP.Proof.AlgebraicGeometry.ActualPencilBoundedRelations
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Algebra.MvPolynomial.Eval

/-! A finitely presented scheme of certificates for an equality on the first
pencil chart. The number of auxiliary coefficients is fixed before base change. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial Matrix

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R T : Type} [CommRing R] [CommRing T] {r d : ℕ}

private abbrev Vec (R : Type) (n : ℕ) := Fin n → R
private abbrev Mat (R : Type) (r d : ℕ) := Matrix (Fin d) (Fin r) R
private abbrev Var (r n : ℕ) := Fin n × Fin r
private abbrev Poly (R : Type) [CommRing R] (r n : ℕ) := MvPolynomial (Var r n) R

private def residual (S T : Mat R r d) :
    (n : ℕ) → (Fin (n + 1) → Vec R d) → Vec R d → (Fin n → Vec R r) →
      Fin (n + 1) → Vec R d
  | 0, v, a, _ => fun _ => v 0 - a
  | n + 1, v, a, w => Fin.cons (v 0 + T *ᵥ w 0 - a)
      (residual S T n (Fin.tail v) (S *ᵥ w 0) (Fin.tail w))

private theorem residual_zero (S T : Mat R r d) (n : ℕ)
    (v : Fin (n + 1) → Vec R d) (a : Vec R d) (w : Fin n → Vec R r) :
    (∀ k j, residual S T n v a w k j = 0) ↔
      actualPencilEquations S.mulVecLin T.mulVecLin n v a w := by
  induction n generalizing a with
  | zero =>
    rw [actualPencilEquations]
    constructor
    · intro h
      exact sub_eq_zero.mp (funext (h 0))
    · intro h k j
      simp only [residual, h, sub_self, Pi.zero_apply]
  | succ n ih =>
    rw [actualPencilEquations, ← ih]
    simp only [residual, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mulVecLin_apply]
    exact and_congr_left' ⟨fun h => sub_eq_zero.mp (funext h),
      fun h j => by rw [h, sub_self, Pi.zero_apply]⟩

private theorem residual_map (S T : Mat R r d) (n : ℕ)
    (v : Fin (n + 1) → Vec R d) (a : Vec R d) (w : Fin n → Vec R r)
    {B : Type} [CommRing B] (f : R →+* B) (k : Fin (n + 1)) (j : Fin d) :
    f (residual S T n v a w k j) =
      residual (S.map f) (T.map f) n (fun i => f ∘ v i) (f ∘ a) (fun i => f ∘ w i) k j := by
  induction n generalizing a with
  | zero => simp only [residual, Pi.sub_apply, map_sub, Function.comp_apply]
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [residual, Fin.cons_zero, Pi.sub_apply, Pi.add_apply, map_add, map_sub,
        RingHom.map_mulVec, Function.comp_apply]
    | succ k =>
      have hs : f ∘ (S *ᵥ w 0) = S.map f *ᵥ (f ∘ w 0) :=
        funext (RingHom.map_mulVec f S (w 0))
      rw [residual, Fin.cons_succ, residual, Fin.cons_succ, ih, hs]
      rfl

variable (S B : Mat R r d) (n : ℕ) (v : Fin (n + 1) → Vec R d) (a : Vec R d)

private def equation (i : Fin (n + 1) × Fin d) : Poly R r n :=
  let c := algebraMap R (Poly R r n)
  residual (S.map c) (B.map c) n (fun k => c ∘ v k) (c ∘ a)
    (fun k j => X (k, j)) i.1 i.2

private def eqns : Ideal (Poly R r n) := Ideal.span (Set.range (equation S B n v a))

/-- Polynomial coordinates for n columns of the lower section module. -/
abbrev actualPencilCertificateRing := Poly R r n ⧸ eqns S B n v a

/-- Both the variables and the linear coefficient equations are finite. -/
theorem actualPencilCertificateRing_finitePresentation :
    Algebra.FinitePresentation R (actualPencilCertificateRing S B n v a) := by
  apply Algebra.FinitePresentation.quotient
  exact Submodule.fg_def.mpr ⟨_, Set.finite_range (equation S B n v a), rfl⟩

variable [Algebra R T]

private theorem specializeEquation (f : Poly R r n →ₐ[R] T) (k : Fin (n + 1)) (j : Fin d) :
    let c := algebraMap R T
    f (equation S B n v a (k, j)) =
      residual (S.map c) (B.map c) n (fun i => c ∘ v i) (c ∘ a)
        (fun i l => f (X (i, l))) k j := by
  let p := algebraMap R (Poly R r n)
  let c := algebraMap R T
  have h (M : Mat R r d) : (M.map p).map f.toRingHom = M.map c :=
    Matrix.ext fun i l => f.commutes (M i l)
  have g (x : Vec R d) : f.toRingHom ∘ (p ∘ x) = c ∘ x := funext fun j => f.commutes (x j)
  have e := residual_map (S.map p) (B.map p) n (fun i => p ∘ v i) (p ∘ a)
    (fun i l => X (i, l)) f.toRingHom k j
  simp only [h, g] at e
  exact e

private theorem vanishes (f : Poly R r n →ₐ[R] T) :
    let c := algebraMap R T
    (∀ y ∈ eqns S B n v a, f y = 0) ↔
      actualPencilEquations (S.map c).mulVecLin (B.map c).mulVecLin n
        (fun i => c ∘ v i) (c ∘ a) (fun i j => f (X (i, j))) := by
  intro c
  rw [← residual_zero]
  change eqns S B n v a ≤ RingHom.ker f.toRingHom ↔ _
  rw [eqns, Ideal.span_le, Set.range_subset_iff]
  constructor
  · intro h i j
    exact (specializeEquation S B n v a f i j).symm.trans (h (i, j))
  · rintro h ⟨i, j⟩
    exact (specializeEquation S B n v a f i j).trans (h i j)

/-- Points over each test algebra are precisely coefficient certificates. -/
def actualPencilCertificateRing_points :
    let c := algebraMap R T
    (actualPencilCertificateRing S B n v a →ₐ[R] T) ≃
      {w : Fin n → Vec T r //
        actualPencilEquations (S.map c).mulVecLin (B.map c).mulVecLin n
          (fun i => c ∘ v i) (c ∘ a) w} := by
  intro c
  let I := eqns S B n v a
  let q := Ideal.Quotient.mkₐ R I
  refine {
    toFun := fun f => ⟨fun i j => f (q (X (i, j))), ?_⟩
    invFun := fun w => Ideal.Quotient.liftₐ I (aeval fun i => w.val i.1 i.2) ?_
    left_inv := ?_
    right_inv := ?_ }
  · apply (vanishes S B n v a (f.comp q)).mp
    intro y hy
    exact (congrArg f (show q y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy)).trans
      (map_zero f)
  · apply (vanishes S B n v a _).mpr
    simpa only [aeval_X] using w.property
  · intro f
    apply Ideal.Quotient.algHom_ext R
    rw [Ideal.Quotient.liftₐ_comp]
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    exact aeval_X _ _
  · intro w
    apply Subtype.ext
    funext i j
    exact aeval_X (fun k : Fin n × Fin r => w.val k.1 k.2) (i, j)

/-- The finite scheme detects the original polynomial identity after any
base change on which the pencil constants have the division property. -/
theorem actualPencilCertificateRing_nonempty_iff
    {M : Type} [AddCommGroup M] [Module T M] [Module (Polynomial T) M]
    (f : Vec T d →ₗ[T] M) (hf : Function.Injective f)
    (hs : Function.Injective (S.map (algebraMap R T)).mulVecLin)
    (ht : ∀ w, f ((B.map (algebraMap R T)).mulVecLin w) =
      (Polynomial.X : Polynomial T) • f ((S.map (algebraMap R T)).mulVecLin w))
    (hdiv : ∀ z : M, (Polynomial.X : Polynomial T) • z ∈ LinearMap.range f →
      ∃ w, f ((S.map (algebraMap R T)).mulVecLin w) = z) :
    Nonempty (actualPencilCertificateRing S B n v a →ₐ[R] T) ↔
      actualPencilRead f n (fun i => algebraMap R T ∘ v i) = f (algebraMap R T ∘ a) := by
  rw [Equiv.nonempty_congr (actualPencilCertificateRing_points (T := T) S B n v a)]
  constructor
  · rintro ⟨⟨w, hw⟩⟩
    exact actualPencilEquations_read _ _ f ht n _ _ w hw
  · intro h
    obtain ⟨w, hw, _⟩ := (actualPencilRead_iff _ _ f ht hs hf hdiv n _ _).mp h
    exact ⟨⟨w, hw⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
