import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPoleComplex
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPoleTensorComparison

/-! Scalar exactness of normalized cochains with any finite number of principal parts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ)
  {V : Type} [AddCommGroup V] [Module R V]

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom

variable (e : C.X 0 →ₗ[R] R) (c : V →ₗ[R] C.X 1) (hc : ∀ v, d C 1 (c v) = 0)
  (K : Type) [CommRing K] [Algebra R K]

private abbrev D := actualNormalizedPoleComplex C e c hc

private abbrev splitZero := TensorProduct.prodRight R K K (C.X 0) V

private abbrev splitOne := TensorProduct.prodRight R K K (C.X 1) R ≪≫ₗ
  (LinearEquiv.refl K (K ⊗[R] C.X 1)).prodCongr (AlgebraTensorModule.rid R K K)

private abbrev augmented :=
  (((d C 0).baseChange K).prod (actualCochainScalarEvaluation K e)).coprod
    ((c.baseChange K).prod (0 : K ⊗[R] V →ₗ[K] K))

private theorem splitZero_d (x : K ⊗[R] (D C e c hc).X 0) :
    splitOne C K ((d (D C e c hc) 0).lTensor K x) =
      augmented C e c K (splitZero (V := V) C K x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
    change C.X 0 × V at x
    rw [LinearMap.lTensor_tmul]
    change splitOne C K (k ⊗ₜ[R] ((D C e c hc).d 0 1 x)) = _
    rw [actualNormalizedPoleComplex_d_zero]
    change (k ⊗ₜ[R] (d C 0 x.1 + c x.2), e x.1 • k) =
      (k ⊗ₜ[R] d C 0 x.1 + k ⊗ₜ[R] c x.2, e x.1 • k + 0)
    rw [tmul_add, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem splitOne_d (x : K ⊗[R] (D C e c hc).X 1) :
    (d (D C e c hc) 1).lTensor K x = (d C 1).baseChange K (splitOne C K x).1 := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
    change C.X 1 × R at x
    rw [LinearMap.lTensor_tmul]
    change k ⊗ₜ[R] ((D C e c hc).d 1 2 x) = _
    rw [actualNormalizedPoleComplex_d_one]
    rfl
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private theorem higher_d (n : ℕ) (x : K ⊗[R] (D C e c hc).X (n + 2)) :
    (d (D C e c hc) (n + 2)).lTensor K x = (d C (n + 2)).lTensor K x := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    exact congrArg (fun a : C.X (n + 3) => k ⊗ₜ[R] a)
      (actualNormalizedPoleComplex_d_succ_succ C e c hc n x)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem squareZero (n : ℕ) (x : K ⊗[R] C.X n) :
    (d C (n + 1)).lTensor K ((d C n).lTensor K x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul k a =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have ha : d C (n + 1) (d C n a) = 0 :=
      ConcreteCategory.congr_hom (C.d_comp_d n (n + 1) (n + 2)) a
    rw [ha, tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

set_option maxHeartbeats 1000000 in
-- Both tensor splittings occur in the degree-zero exactness calculation.
/-- The pole directions account for the first cohomology. A constant then fixes
the specified evaluation, independently of the chosen solution of the boundary equation. -/
theorem actualNormalizedPoleComplex_scalarExact
    (hinj : Function.Injective (augmented C e c K))
    (hconst : ∀ a : K, ∃ x, (d C 0).baseChange K x = 0 ∧ actualCochainScalarEvaluation K e x = a)
    (hspan : Function.Exact (((d C 0).baseChange K).coprod (c.baseChange K)) ((d C 1).baseChange K))
    (hhigher : ∀ n, Function.Exact ((d C (n + 1)).lTensor K) ((d C (n + 2)).lTensor K)) :
    actualCochainScalarExact (D C e c hc) K := by
  constructor
  · intro x y h
    apply (splitZero (V := V) C K).injective
    apply hinj
    rw [← splitZero_d C e c hc K, ← splitZero_d C e c hc K, h]
  · intro n z
    constructor
    · intro hz
      rcases n with _ | _ | n
      · have hz' : (d C 1).baseChange K (splitOne C K z).1 = 0 :=
          (splitOne_d C e c hc K z).symm.trans hz
        obtain ⟨⟨x, v⟩, hx⟩ := (hspan _).mp hz'
        obtain ⟨u, hu, heu⟩ := hconst ((splitOne C K z).2 - actualCochainScalarEvaluation K e x)
        refine ⟨(splitZero (V := V) C K).symm (u + x, v), (splitOne C K).injective ?_⟩
        rw [splitZero_d, LinearEquiv.apply_symm_apply]
        apply Prod.ext
        · change (d C 0).baseChange K (u + x) + (c.baseChange K) v = _
          rw [map_add, hu, zero_add ((d C 0).baseChange K x)]
          exact hx
        · change actualCochainScalarEvaluation K e (u + x) + 0 = _
          rw [map_add, heu, sub_add_cancel, add_zero]
      · obtain ⟨x, hx⟩ := (hhigher 0 z).mp ((higher_d C e c hc K 0 z).symm.trans hz)
        refine ⟨(splitOne C K).symm (x, 0), ?_⟩
        rw [splitOne_d, LinearEquiv.apply_symm_apply]
        exact hx
      · obtain ⟨x, hx⟩ := (hhigher (n + 1) z).mp
          ((higher_d C e c hc K (n + 1) z).symm.trans hz)
        exact ⟨x, (higher_d C e c hc K n x).trans hx⟩
    · rintro ⟨x, rfl⟩
      exact squareZero (D C e c hc) K n x

end WP.AlgebraicGeometry
