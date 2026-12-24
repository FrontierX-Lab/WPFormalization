import Papers.WP.Proof.AlgebraicGeometry.ActualCochainClassAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatCochainScalarExact
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! The extra direction of the augmented original Čech complex commutes with scalar pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (C : CochainComplex (ModuleCat R) ℕ) (E : CochainComplex (ModuleCat S) ℕ)

private abbrev d {A : Type} [CommRing A] (P : CochainComplex (ModuleCat A) ℕ) (n : ℕ) :=
  (P.d n (n + 1)).hom

variable (c : C.X 2) (hc : d C 2 c = 0) (z : E.X 2) (hz : d E 2 z = 0)

private abbrev D := actualCochainClassAugmentation C c hc
private abbrev G := actualCochainClassAugmentation E z hz

/-- The original tensor comparison with one more copy of the ground in degree one. -/
def actualCochainClassAugmentation_scalarEquiv
    (e : ∀ n, S ⊗[R] C.X n ≃ₗ[S] E.X n) (n : ℕ) :
    S ⊗[R] (D C c hc).X n ≃ₗ[S] (G E z hz).X n := by
  rcases n with _ | _ | n
  · exact e 0
  · exact TensorProduct.prodRight R S S (C.X 1) R ≪≫ₗ
      (e 1).prodCongr (AlgebraTensorModule.rid R S S)
  · exact e (n + 2)

variable (e : ∀ n, S ⊗[R] C.X n ≃ₗ[S] E.X n)

private abbrev e' := actualCochainClassAugmentation_scalarEquiv C E c hc z hz e

private theorem e'_one_tmul (s : S) (a : C.X 1 × R) :
    e' C E c hc z hz e 1 (s ⊗ₜ[R] a) = (e 1 (s ⊗ₜ[R] a.1), a.2 • s) := rfl

private theorem e'_comm
    (he : ∀ n (x : S ⊗[R] C.X n), e (n + 1) ((d C n).lTensor S x) = d E n (e n x))
    (hcz : e 2 ((1 : S) ⊗ₜ[R] c) = z) (n : ℕ) (u : S ⊗[R] (D C c hc).X n) :
    e' C E c hc z hz e (n + 1) ((d (D C c hc) n).lTensor S u) =
      d (G E z hz) n (e' C E c hc z hz e n u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul s a =>
    rw [LinearMap.lTensor_tmul]
    rcases n with _ | _ | n
    · change e' C E c hc z hz e 1 (s ⊗ₜ[R] ((D C c hc).d 0 1 a)) =
        (G E z hz).d 0 1 (e 0 (s ⊗ₜ[R] a))
      rw [actualCochainClassAugmentation_d_zero, actualCochainClassAugmentation_d_zero,
        e'_one_tmul, zero_smul]
      exact Prod.ext (by simpa only [LinearMap.lTensor_tmul] using he 0 (s ⊗ₜ[R] a)) rfl
    · change C.X 1 × R at a
      change e 2 (s ⊗ₜ[R] ((D C c hc).d 1 2 a)) =
        (G E z hz).d 1 2 (e' C E c hc z hz e 1 (s ⊗ₜ[R] a))
      rw [actualCochainClassAugmentation_d_one, actualCochainClassAugmentation_d_one,
        e'_one_tmul, TensorProduct.tmul_add, map_add]
      have ha := he 1 (s ⊗ₜ[R] a.1)
      rw [LinearMap.lTensor_tmul] at ha
      rw [ha]
      congr 1
      change e 2 (s ⊗ₜ[R] (a.2 • c)) = (a.2 • s) • z
      calc
        _ = e 2 ((a.2 • s) ⊗ₜ[R] c) :=
          congrArg (e 2) (TensorProduct.smul_tmul a.2 s c).symm
        _ = _ := by
          rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, hcz]
    · change e (n + 3) (s ⊗ₜ[R] ((D C c hc).d (n + 2) (n + 3) a)) =
        (G E z hz).d (n + 2) (n + 3) (e (n + 2) (s ⊗ₜ[R] a))
      rw [actualCochainClassAugmentation_d_succ_succ, actualCochainClassAugmentation_d_succ_succ]
      simpa only [LinearMap.lTensor_tmul] using he (n + 2) (s ⊗ₜ[R] a)

/-- Exactness of the augmented complex on an actual Cartesian fibre gives exactness
of its scalar tensor. The class must be the tensor image of the original cocycle. -/
theorem actualCochainClassAugmentation_scalarExact_of_equivs
    (he : ∀ n (x : S ⊗[R] C.X n), e (n + 1) ((d C n).lTensor S x) = d E n (e n x))
    (hcz : e 2 ((1 : S) ⊗ₜ[R] c) = z)
    (hi : Function.Injective (d (G E z hz) 0))
    (hExact : ∀ n, Function.Exact (d (G E z hz) n) (d (G E z hz) (n + 1))) :
    actualCochainScalarExact (D C c hc) S := by
  let f := e' C E c hc z hz e
  have hf := e'_comm C E c hc z hz e he hcz
  constructor
  · intro x y hxy
    apply (f 0).injective
    apply hi
    exact (hf 0 x).symm.trans ((congrArg (f 1) hxy).trans (hf 0 y))
  · intro n x
    constructor
    · intro hx
      have hx' : d (G E z hz) (n + 1) (f (n + 1) x) = 0 := by
        rw [← hf, hx, map_zero]
      obtain ⟨a, ha⟩ := (hExact n _).mp hx'
      refine ⟨(f n).symm a, (f (n + 1)).injective ?_⟩
      rw [hf, LinearEquiv.apply_symm_apply]
      exact ha
    · rintro ⟨a, rfl⟩
      apply (f (n + 2)).injective
      rw [hf, hf, map_zero]
      exact (hExact n _).mpr ⟨f n a, rfl⟩

/-- Exactness of every actual scalar-tensored differential, including degree zero,
descends across a faithfully flat extension of the specified scalars. -/
theorem actualCochainScalarExact_descend_tower
    {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] (h : actualCochainScalarExact C T) :
    actualCochainScalarExact C S := by
  let f (n : ℕ) := (d C n).baseChange S
  let g (n : ℕ) := (d C n).baseChange T
  let j (n : ℕ) := AlgebraTensorModule.cancelBaseChange R S T T (C.X n)
  have hComm (n : ℕ) (x : T ⊗[S] (S ⊗[R] C.X n)) :
      j (n + 1) ((f n).lTensor T x) = g n (j n x) := by
    change j (n + 1) (((d C n).baseChange S).baseChange T x) =
      (d C n).baseChange T (j n x)
    rw [LinearMap.baseChange_baseChange]
    exact (j (n + 1)).apply_symm_apply _
  constructor
  · apply (Module.FaithfullyFlat.lTensor_injective_iff_injective S T (f 0)).mp
    intro x y hxy
    apply (j 0).injective
    apply h.1
    exact (hComm 0 x).symm.trans ((congrArg (j 1) hxy).trans (hComm 0 y))
  · intro n
    apply (Module.FaithfullyFlat.lTensor_exact_iff_exact S T (f n) (f (n + 1))).mp
    intro x
    constructor
    · intro hx
      have hz : g (n + 1) (j (n + 1) x) = 0 := by rw [← hComm, hx, map_zero]
      obtain ⟨a, ha⟩ := (h.2 n _).mp hz
      refine ⟨(j n).symm a, (j (n + 1)).injective ?_⟩
      rw [hComm, LinearEquiv.apply_symm_apply]
      exact ha
    · rintro ⟨a, rfl⟩
      apply (j (n + 2)).injective
      rw [hComm, hComm, map_zero]
      exact (h.2 n _).mpr ⟨j n a, rfl⟩

end WP.AlgebraicGeometry
