import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Flat.Basic

/-! Exactness of all nonnegative degrees after scalar tensoring a cochain
complex. Exactness starts with injectivity at degree zero. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat R) ℕ)

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom

/-- A cochain complex is exact at every degree after tensoring by the
specified coefficient module. -/
def actualCochainScalarExact (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Function.Injective ((d C 0).lTensor M) ∧
    ∀ n, Function.Exact ((d C n).lTensor M) ((d C (n + 1)).lTensor M)

section Coefficients

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module R A] [Module R B] [Module R D]
  (i : A →ₗ[R] B) (p : B →ₗ[R] D)

private theorem tensorDifferential_rTensor {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (u : M →ₗ[R] N) (n : ℕ) (x : M ⊗[R] C.X n) :
    (d C n).lTensor N (u.rTensor (C.X n) x) =
      u.rTensor (C.X (n + 1)) ((d C n).lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorDifferential_square_zero {M : Type} [AddCommGroup M] [Module R M]
    (n : ℕ) (x : M ⊗[R] C.X n) :
    (d C (n + 1)).lTensor M ((d C n).lTensor M x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul m z =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (C.d_comp_d n (n + 1) (n + 2))) z
    change d C (n + 1) (d C n z) = 0 at e
    rw [e, tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

set_option maxHeartbeats 650000 in
-- Explicit tensor diagrams keep the coefficient sequence at each original degree.
/-- Exact cochains on the ends of a short exact coefficient sequence give
exact cochains in the middle when the original complex has flat terms. -/
theorem actualCochainScalarExact_of_shortExact
    (hFlat : ∀ n, Module.Flat R (C.X n)) (hi : Function.Injective i)
    (hp : Function.Surjective p) (h : Function.Exact i p)
    (hA : actualCochainScalarExact C A) (hD : actualCochainScalarExact C D) :
    actualCochainScalarExact C B := by
  let I (n : ℕ) := i.rTensor (C.X n)
  let P (n : ℕ) := p.rTensor (C.X n)
  have hI (n) : Function.Injective (I n) :=
    letI := hFlat n
    Module.Flat.rTensor_preserves_injective_linearMap i hi
  have hP (n) : Function.Surjective (P n) := LinearMap.rTensor_surjective _ hp
  have hIP (n) : Function.Exact (I n) (P n) :=
    letI := hFlat n
    Module.Flat.rTensor_exact _ h
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hzD : (d C 0).lTensor D (P 0 z) = 0 := by
      rw [tensorDifferential_rTensor, hz, map_zero]
    have hpz : P 0 z = 0 := hD.1 (hzD.trans (map_zero _).symm)
    obtain ⟨zA, hzA⟩ := (hIP 0 z).mp hpz
    have hzA' : (d C 0).lTensor A zA = 0 := hI 1 (by
      rw [← tensorDifferential_rTensor, hzA, hz, map_zero])
    rw [← hzA, hA.1 (hzA'.trans (map_zero _).symm), map_zero]
  · intro n z
    constructor
    · intro hz
      have hzD : (d C (n + 1)).lTensor D (P (n + 1) z) = 0 := by
        rw [tensorDifferential_rTensor, hz, map_zero]
      obtain ⟨v, hv⟩ := (hD.2 n (P (n + 1) z)).mp hzD
      obtain ⟨w, hw⟩ := hP n v
      have hz' : P (n + 1) (z - (d C n).lTensor B w) = 0 := by
        rw [map_sub, ← tensorDifferential_rTensor, hw, hv, sub_self]
      obtain ⟨a,ha⟩ := (hIP (n + 1) _).mp hz'
      have haa : (d C (n + 1)).lTensor A a = 0 := hI (n + 2) (by
        rw [← tensorDifferential_rTensor, ha, map_sub, hz, tensorDifferential_square_zero,
          sub_zero, map_zero])
      obtain ⟨b,hb⟩ := (hA.2 n a).mp haa
      refine ⟨I n b + w, ?_⟩
      rw [map_add, tensorDifferential_rTensor, hb, ha, sub_add_cancel]
    · rintro ⟨w,rfl⟩
      exact tensorDifferential_square_zero C n w

set_option maxHeartbeats 850000 in
-- The degree-zero case uses initial injectivity, and all other degrees use the preceding boundary.
/-- If the right term of a short exact coefficient sequence has exact
cochains, a cycle whose image is a boundary was already a boundary. -/
theorem actualCochainScalar_boundary_of_shortExact
    (hFlat : ∀ n, Module.Flat R (C.X n)) (hi : Function.Injective i)
    (hp : Function.Surjective p) (h : Function.Exact i p)
    (hD : actualCochainScalarExact C D) (n : ℕ) (z : A ⊗[R] C.X (n + 1))
    (w : B ⊗[R] C.X n)
    (hw : (d C n).lTensor B w = i.rTensor (C.X (n + 1)) z) :
    ∃ v, (d C n).lTensor A v = z := by
  let I (n : ℕ) := i.rTensor (C.X n)
  let P (n : ℕ) := p.rTensor (C.X n)
  have hI (j) : Function.Injective (I j) :=
    letI := hFlat j
    Module.Flat.rTensor_preserves_injective_linearMap i hi
  have hIP (j) : Function.Exact (I j) (P j) :=
    letI := hFlat j
    Module.Flat.rTensor_exact _ h
  have hwD : (d C n).lTensor D (P n w) = 0 := by
    rw [tensorDifferential_rTensor, hw]
    exact (hIP (n + 1) _).mpr ⟨z,rfl⟩
  obtain ⟨w',hw',hw'd⟩ : ∃ w' : B ⊗[R] C.X n,
      P n w' = 0 ∧ (d C n).lTensor B w' = (d C n).lTensor B w := by
    cases n with
    | zero =>
      exact ⟨w,hD.1 (hwD.trans (map_zero _).symm),rfl⟩
    | succ j =>
      obtain ⟨u,hu⟩ := (hD.2 j (P (j + 1) w)).mp hwD
      obtain ⟨v,hv⟩ := LinearMap.rTensor_surjective (C.X j) hp u
      refine ⟨w - (d C j).lTensor B v, ?_, ?_⟩
      · rw [map_sub, ← tensorDifferential_rTensor, hv, hu, sub_self]
      · rw [map_sub, tensorDifferential_square_zero, sub_zero]
  obtain ⟨v,hv⟩ := (hIP n w').mp hw'
  exact ⟨v, hI (n + 1) (by rw [← tensorDifferential_rTensor, hv, hw'd, hw])⟩

end Coefficients

end WP.AlgebraicGeometry
