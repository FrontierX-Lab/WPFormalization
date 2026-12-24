import Mathlib.Algebra.Polynomial.Module.TensorProduct

/-! A linear presentation on an affine pencil chart. The two maps between
consecutive twists give the relation matrix, without choosing bases. -/

noncomputable section
set_option autoImplicit false

open Polynomial TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]

private inductive Expansion (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] :
    R[X] ⊗[R] V → Prop where
  | zero : Expansion R V 0
  | step (v : V) {a : R[X] ⊗[R] V} : Expansion R V a →
      Expansion R V ((1 : R[X]) ⊗ₜ[R] v + (X : R[X]) • a)

private theorem Expansion.add {a b : R[X] ⊗[R] V} (ha : Expansion R V a)
    (hb : Expansion R V b) : Expansion R V (a + b) := by
  induction ha generalizing b with
  | zero => rwa [zero_add]
  | step v hv ih =>
    cases hb with
    | zero =>
      rw [add_zero]
      exact .step v hv
    | step w hw =>
      rw [add_add_add_comm, ← tmul_add, ← smul_add]
      exact .step _ (ih hw)

private theorem expansion (a : R[X] ⊗[R] V) : Expansion R V a := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h k => exact h.add k
  | tmul p v =>
    induction p using Polynomial.induction_on with
    | C r =>
      have h : (r • (1 : R[X])) = C r := by rw [Algebra.smul_def, mul_one]; rfl
      rw [← h, smul_tmul]
      simpa using (Expansion.step (R := R) (r • v) .zero)
    | add _ _ h k =>
      rw [add_tmul]
      exact h.add k
    | monomial n r h =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X, ← smul_eq_mul, ← smul_tmul']
      simpa using (Expansion.step (0 : V) h)

private theorem constant_eq_shift {v : V} {a : R[X] ⊗[R] V}
    (e : (1 : R[X]) ⊗ₜ[R] v = (X : R[X]) • a) : v = 0 ∧ a = 0 := by
  let E := PolynomialModule.polynomialTensorProductLEquivPolynomialModule R V
  have h : PolynomialModule.lsingle R 0 v = (X : R[X]) • E a := by
    rw [← map_smul, ← e]
    change _ = (1 : R[X]) • PolynomialModule.lsingle R 0 v
    rw [one_smul]
  rw [← monomial_one_one_eq_X] at h
  constructor
  · have k := congrArg (fun p : PolynomialModule R V => p.coeff 0) h
    simpa [PolynomialModule.lsingle_apply] using k
  · apply E.injective
    rw [map_zero]
    apply PolynomialModule.coeff_injective
    ext n
    have k := congrArg (fun p : PolynomialModule R V => p.coeff (n + 1)) h
    simpa [PolynomialModule.lsingle_apply] using k.symm

variable (s t : W →ₗ[R] V)

/-- The pencil of linear relations, over the original polynomial ring. -/
def actualPencilRelation : R[X] ⊗[R] W →ₗ[R[X]] R[X] ⊗[R] V :=
  LinearMap.liftBaseChange R[X]
    (((TensorProduct.mk R R[X] V X).comp s) - ((TensorProduct.mk R R[X] V 1).comp t))

private theorem onConstant (w : W) :
    actualPencilRelation s t ((1 : R[X]) ⊗ₜ[R] w) =
      (X : R[X]) • ((1 : R[X]) ⊗ₜ[R] s w) - (1 : R[X]) ⊗ₜ[R] t w := by
  rw [actualPencilRelation, LinearMap.liftBaseChange_one_tmul, smul_tmul', smul_eq_mul, mul_one]
  rfl

private theorem zero_of_constant_relation (hs : Function.Injective s)
    (z : R[X] ⊗[R] W) (v : V)
    (h : actualPencilRelation s t z = (1 : R[X]) ⊗ₜ[R] v) : z = 0 ∧ v = 0 := by
  induction expansion z generalizing v with
  | zero =>
    refine ⟨rfl, (constant_eq_shift (a := (0 : R[X] ⊗[R] V)) ?_).1⟩
    rw [← h, map_zero, smul_zero]
  | @step w a _ ih =>
    rw [map_add, onConstant, map_smul, sub_add_eq_add_sub, sub_eq_iff_eq_add,
      ← smul_add, ← tmul_add] at h
    obtain ⟨hv, he⟩ := constant_eq_shift h.symm
    have ha : actualPencilRelation s t a = (1 : R[X]) ⊗ₜ[R] (-s w) := by
      rw [tmul_neg, eq_neg_iff_add_eq_zero, add_comm]
      exact he
    obtain ⟨ha, hw⟩ := ih _ ha
    have hw' : w = 0 := hs ((neg_eq_zero.mp hw).trans (map_zero s).symm)
    refine ⟨?_, ?_⟩
    · rw [ha, hw', tmul_zero, smul_zero, add_zero]
    · simpa only [hw', map_zero, add_zero] using hv

/-- The relation matrix is injective as soon as multiplication by the
first member of the pencil is injective on the lower twist. -/
theorem actualPencilRelation_injective (hs : Function.Injective s) :
    Function.Injective (actualPencilRelation s t) := by
  intro x y h
  apply sub_eq_zero.mp
  exact (zero_of_constant_relation s t hs (x - y) 0
    (by rw [map_sub, h, sub_self, tmul_zero])).1

variable {M : Type} [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    (f : V →ₗ[R] M)
    (hf : Function.Injective f) (ht : ∀ w, f (t w) = (X : R[X]) • f (s w))
    (hdiv : ∀ z : M, (X : R[X]) • z ∈ LinearMap.range f → ∃ w, f (s w) = z)

include hf ht hdiv in
private theorem reduceToConstant (z : R[X] ⊗[R] V) (v : V)
    (h : f.liftBaseChange R[X] z = f v) :
    z - (1 : R[X]) ⊗ₜ[R] v ∈ LinearMap.range (actualPencilRelation s t) := by
  induction expansion z generalizing v with
  | zero =>
    have hv : v = 0 := hf (by rw [← h, map_zero, map_zero])
    rw [hv, tmul_zero, sub_zero]
    exact Submodule.zero_mem _
  | @step a z _ ih =>
    rw [map_add, LinearMap.liftBaseChange_one_tmul, map_smul] at h
    obtain ⟨w, hw⟩ := hdiv (f.liftBaseChange R[X] z)
      ⟨v - a, by rw [map_sub, ← h, add_sub_cancel_left]⟩
    have hv : v = a + t w := hf (by rw [map_add, ht, hw, h])
    have ha := ih (s w) hw.symm
    have hb : actualPencilRelation s t ((1 : R[X]) ⊗ₜ[R] w) ∈
        LinearMap.range (actualPencilRelation s t) := ⟨_, rfl⟩
    have hc := Submodule.add_mem _ (Submodule.smul_mem _ (X : R[X]) ha) hb
    rw [smul_sub, onConstant, ← add_sub_assoc, sub_add_cancel] at hc
    rw [hv, tmul_add, add_sub_add_left_eq_sub]
    exact hc

include hf ht hdiv in
/-- Division on the other chart gives every relation among the restricted sections. -/
theorem actualPencilRelation_exact :
    LinearMap.range (actualPencilRelation s t) = LinearMap.ker (f.liftBaseChange R[X]) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    induction expansion z with
    | zero => rw [map_zero, map_zero]
    | step w _ ih =>
      rw [map_add, onConstant, map_smul, map_add, map_sub, map_smul, map_smul,
        LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul, ht, ih,
        sub_self, smul_zero, add_zero]
  · intro z hz
    have h := reduceToConstant s t f hf ht hdiv z 0
      ((LinearMap.mem_ker.mp hz).trans (map_zero f).symm)
    rwa [tmul_zero, sub_zero] at h

include hf ht hdiv in
/-- A presentation by the two consecutive section modules on the pencil chart. -/
theorem actualFinitePencilLinearPresentation (hs : Function.Injective s)
    (hgen : Submodule.span R[X] (LinearMap.range f : Set M) = ⊤) :
    Function.Injective (actualPencilRelation s t) ∧
      LinearMap.range (actualPencilRelation s t) = LinearMap.ker (f.liftBaseChange R[X]) ∧
      Function.Surjective (f.liftBaseChange R[X]) :=
  ⟨actualPencilRelation_injective s t hs, actualPencilRelation_exact s t f hf ht hdiv,
    LinearMap.range_eq_top.mp ((LinearMap.range_liftBaseChange R[X] f).trans hgen)⟩

end WP.AlgebraicGeometry.MarkedCurves
