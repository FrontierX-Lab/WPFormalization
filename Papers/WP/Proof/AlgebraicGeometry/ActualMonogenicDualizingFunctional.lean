import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Data.Fin.Rev

/-! The genuine relative dual of a finite monogenic algebra is generated
by the top coefficient of its original monic remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial Matrix

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)

local notation "B" => AdjoinRoot f

/-- The top coefficient of the original monic remainder. -/
def actualMonogenicDualizingFunctional : B →ₗ[R] R :=
  (Polynomial.lcoeff R (f.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hf)

private theorem coefficient_power (m : ℕ) (hm : m < f.natDegree) :
    actualMonogenicDualizingFunctional hf (AdjoinRoot.root f ^ m) =
      if m = f.natDegree - 1 then 1 else 0 := by
  change (AdjoinRoot.modByMonicHom hf (AdjoinRoot.root f ^ m)).coeff (f.natDegree - 1) = _
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hf).mpr, coeff_X_pow]
  · by_cases h : m = f.natDegree - 1
    · subst m
      rfl
    · simp [h, Ne.symm h]
  · rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hm

/-- The actual coefficient pairing of two elements of the monogenic algebra. -/
def actualMonogenicDualizingPairing : B →ₗ[R] Module.Dual R B where
  toFun a := (actualMonogenicDualizingFunctional hf).comp (LinearMap.mulLeft R a)
  map_add' a b := by
    ext x
    change actualMonogenicDualizingFunctional hf ((a + b) * x) =
      actualMonogenicDualizingFunctional hf (a * x) + actualMonogenicDualizingFunctional hf (b * x)
    rw [add_mul, map_add]
  map_smul' r a := by
    ext x
    change actualMonogenicDualizingFunctional hf ((r • a) * x) =
      r • actualMonogenicDualizingFunctional hf (a * x)
    rw [smul_mul_assoc, map_smul]

private abbrev basis : Module.Basis (Fin f.natDegree) R B := AdjoinRoot.powerBasisAux' hf
private abbrev reverseBasis : Module.Basis (Fin f.natDegree) R B :=
  (basis hf).reindex Fin.revPerm
private abbrev G : Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  LinearMap.toMatrix (reverseBasis hf) (basis hf).dualBasis (actualMonogenicDualizingPairing hf)

omit [Nontrivial R] in
private theorem basis_power (i : Fin f.natDegree) :
    basis hf i = AdjoinRoot.root f ^ i.val :=
  (AdjoinRoot.powerBasis' hf).basis_eq_pow i

omit [Nontrivial R] in
private theorem entries (i j : Fin f.natDegree) :
    G hf i j =
      actualMonogenicDualizingFunctional hf (AdjoinRoot.root f ^ (j.rev.val + i.val)) := by
  change LinearMap.toMatrix (reverseBasis hf) (basis hf).dualBasis
      (actualMonogenicDualizingPairing hf) i j = _
  rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
  change actualMonogenicDualizingFunctional hf (((reverseBasis hf) j) * (basis hf i)) = _
  simp only [reverseBasis, Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    basis_power, pow_add]

private theorem gram_det : (G hf).det = 1 := by
  have h : (G hf).IsLowerTriangular := by
    intro i j hij
    have hi : i.val < j.val := hij
    rw [entries, coefficient_power hf _ (by rw [Fin.val_rev]; omega)]
    exact ite_eq_right (by rw [Fin.val_rev]; omega)
  rw [det_of_isLowerTriangular _ h]
  have hdiag (i : Fin f.natDegree) : G hf i i = 1 := by
    rw [entries, coefficient_power hf _ (by rw [Fin.val_rev]; omega)]
    exact ite_eq_left (by rw [Fin.val_rev]; omega)
  simp only [hdiag, Finset.prod_const_one]

/-- Evaluation by the top remainder coefficient gives the true dual
module over the original ground, including nonreduced ground rings. -/
def actualMonogenicDualizingEquiv : B ≃ₗ[R] Module.Dual R B :=
  ((G hf).toLinearEquiv (reverseBasis hf) (by rw [gram_det]; exact isUnit_one)).trans
    ((reverseBasis hf).equiv (basis hf).dualBasis (Equiv.refl _))

/-- The chosen dualizing equivalence evaluates by the actual top coefficient. -/
theorem actualMonogenicDualizingEquiv_apply (a b : B) :
    actualMonogenicDualizingEquiv hf a b = actualMonogenicDualizingFunctional hf (a * b) := by
  suffices h : (actualMonogenicDualizingEquiv hf).toLinearMap =
      actualMonogenicDualizingPairing hf by
    exact DFunLike.congr_fun (DFunLike.congr_fun h a) b
  apply (LinearMap.toMatrix (reverseBasis hf) (basis hf).dualBasis).injective
  rw [show (actualMonogenicDualizingEquiv hf).toLinearMap =
      ((reverseBasis hf).equiv (basis hf).dualBasis (Equiv.refl _)).toLinearMap.comp
        (Matrix.toLin (reverseBasis hf) (reverseBasis hf) (G hf)) from rfl,
    LinearMap.toMatrix_comp (reverseBasis hf) (reverseBasis hf) (basis hf).dualBasis,
    LinearMap.toMatrix_toLin]
  have h₁ : LinearMap.toMatrix (reverseBasis hf) (basis hf).dualBasis
      ((reverseBasis hf).equiv (basis hf).dualBasis (Equiv.refl _)).toLinearMap = 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (basis hf).dualBasis.repr
      ((reverseBasis hf).equiv (basis hf).dualBasis (Equiv.refl _) (reverseBasis hf j)) i = _
    rw [Module.Basis.equiv_apply]
    simp [Matrix.one_apply, Finsupp.single_apply]
  rw [h₁, one_mul]

/-- Multiplication acts on the true relative dual by precomposition. -/
theorem actualMonogenicDualizingEquiv_mul (a b c : B) :
    actualMonogenicDualizingEquiv hf (a * b) c =
      actualMonogenicDualizingEquiv hf b (a * c) := by
  rw [actualMonogenicDualizingEquiv_apply, actualMonogenicDualizingEquiv_apply]
  congr 1
  ring

section Separable

variable {K : Type} [Field K] {p : K[X]} (hp : p.Monic)
    [Fact (Irreducible p)] [Algebra.IsSeparable K (AdjoinRoot p)]

/-- On the separable generic monogenic field, the original top coefficient
is the ordinary trace divided by the derivative of the original equation. -/
theorem actualMonogenicDualizingFunctional_eq_trace_div_derivative (a : AdjoinRoot p) :
    actualMonogenicDualizingFunctional hp a =
      Algebra.trace K (AdjoinRoot p) (a / aeval (AdjoinRoot.root p) p.derivative) := by
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  let : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis pb.basis
  have hgen : pb.gen = AdjoinRoot.root p := rfl
  have hmin : minpoly K pb.gen = p := AdjoinRoot.minpoly_powerBasis_gen_of_monic hp
  have hInt : IsIntegral K pb.gen := Algebra.IsIntegral.isIntegral _
  have hdeg : 0 < p.natDegree := by
    rw [← hmin]
    exact minpoly.natDegree_pos hInt
  let i : Fin pb.dim := ⟨p.natDegree - 1, by change p.natDegree - 1 < p.natDegree; omega⟩
  have hi : (minpolyDiv K pb.gen).natDegree = i.val := by
    rw [natDegree_minpolyDiv, hmin]
  have hcoeff : (minpolyDiv K pb.gen).coeff i = 1 := by
    rw [← hi]
    exact (minpolyDiv_monic hInt).leadingCoeff
  have hDual : pb.basis.traceDual i = (aeval (AdjoinRoot.root p) p.derivative)⁻¹ := by
    rw [Module.Basis.traceDual_powerBasis_eq, hcoeff, hmin, hgen, one_div]
  let φ := (Algebra.trace K (AdjoinRoot p)).comp
    (LinearMap.mulLeft K (pb.basis.traceDual i))
  have h : actualMonogenicDualizingFunctional hp = φ := by
    apply pb.basis.ext
    intro j
    change actualMonogenicDualizingFunctional hp (pb.basis j) =
      Algebra.trace K (AdjoinRoot p) (pb.basis.traceDual i * pb.basis j)
    rw [Module.Basis.trace_traceDual_mul, PowerBasis.coe_basis, hgen,
      coefficient_power hp j.val j.isLt]
    simp only [Fin.ext_iff]
    rfl
  have ha := DFunLike.congr_fun h a
  change actualMonogenicDualizingFunctional hp a =
    Algebra.trace K (AdjoinRoot p) (pb.basis.traceDual i * a) at ha
  rwa [hDual, mul_comm, ← div_eq_mul_inv] at ha

end Separable

end WP.AlgebraicGeometry
