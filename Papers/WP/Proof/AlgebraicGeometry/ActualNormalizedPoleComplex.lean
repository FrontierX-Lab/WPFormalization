import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianFlatCochainDetection
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! A finite family of pole cocycles and evaluation of the regular part at a marked point. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ)

private abbrev δ (n : ℕ) := (C.d n (n + 1)).hom

private abbrev term (V : Type) [AddCommGroup V] [Module R V] : ℕ → ModuleCat R
  | 0 => ModuleCat.of R (C.X 0 × V)
  | 1 => ModuleCat.of R (C.X 1 × R)
  | n + 2 => C.X (n + 2)

variable {V : Type} [AddCommGroup V] [Module R V]
  (e : C.X 0 →ₗ[R] R) (c : V →ₗ[R] C.X 1) (hc : ∀ v, δ C 1 (c v) = 0)

private abbrev differential : ∀ n, term C V n ⟶ term C V (n + 1)
  | 0 => ModuleCat.ofHom (((δ C 0).prod e).coprod (c.prod (0 : V →ₗ[R] R)))
  | 1 => ModuleCat.ofHom ((δ C 1).comp (LinearMap.fst R (C.X 1) R))
  | n + 2 => C.d (n + 2) (n + 3)

/-- The correction records the chosen pole coefficients and the value of the regular part.
From degree two onwards the cochains and maps are the original ones. -/
def actualNormalizedPoleComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (term C V) (differential C e c) (by
    intro n
    rcases n with _ | _ | n
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change δ C 1 (δ C 0 x.1 + c x.2) = 0
      rw [map_add, hc, add_zero]
      exact ConcreteCategory.congr_hom (C.d_comp_d 0 1 2) x.1
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change δ C 2 (δ C 1 x.1) = 0
      exact ConcreteCategory.congr_hom (C.d_comp_d 1 2 3) x.1
    · exact C.d_comp_d (n + 2) (n + 3) (n + 4))

private abbrev D := actualNormalizedPoleComplex C e c hc

private theorem normalized_d (n : ℕ) :
    (D C e c hc).d n (n + 1) = differential C e c n :=
  CochainComplex.of_d (term C V) (differential C e c) n

theorem actualNormalizedPoleComplex_d_zero (x : C.X 0 × V) :
    (D C e c hc).d 0 1 x = (δ C 0 x.1 + c x.2, e x.1) := by
  rw [normalized_d]
  exact Prod.ext rfl (add_zero _)

theorem actualNormalizedPoleComplex_d_one (x : C.X 1 × R) :
    (D C e c hc).d 1 2 x = δ C 1 x.1 := by
  rw [normalized_d]
  rfl

theorem actualNormalizedPoleComplex_d_succ_succ (n : ℕ) (x : C.X (n + 2)) :
    (D C e c hc).d (n + 2) (n + 3) x = δ C (n + 2) x := by
  rw [normalized_d]
  rfl

/-- A pair of flat cochain terms is flat, with no finiteness restriction on either term. -/
theorem actualFlatCochainPair (M N : Type) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N] :
    Module.Flat R (M × N) := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro U W _ _ _ _ f hf
  have hM := Module.Flat.lTensor_preserves_injective_linearMap (M := M) f hf
  have hN := Module.Flat.lTensor_preserves_injective_linearMap (M := N) f hf
  let a := TensorProduct.prodLeft R R M N U
  let b := TensorProduct.prodLeft R R M N W
  have square : b.toLinearMap.comp (f.lTensor (M × N)) =
      (LinearMap.prodMap (f.lTensor M) (f.lTensor N)).comp a.toLinearMap := by
    ext <;> simp [a, b, TensorProduct.prodLeft_tmul]
  intro x y hxy
  have h := congrArg b hxy
  change (b.toLinearMap.comp (f.lTensor (M × N))) x =
    (b.toLinearMap.comp (f.lTensor (M × N))) y at h
  rw [square] at h
  exact a.injective (Prod.ext (hM (congrArg Prod.fst h)) (hN (congrArg Prod.snd h)))

theorem actualNormalizedPoleComplex_flat [Module.Flat R V]
    (hFlat : ∀ n, Module.Flat R (C.X n)) (n : ℕ) : Module.Flat R ((D C e c hc).X n) := by
  rcases n with _ | _ | n
  · let : Module.Flat R (C.X 0) := hFlat 0
    exact actualFlatCochainPair (R := R) (C.X 0) V
  · let : Module.Flat R (C.X 1) := hFlat 1
    exact actualFlatCochainPair (R := R) (C.X 1) R
  · exact hFlat (n + 2)

/-- Exact prime fibres correct each overlap cycle on the original base, with prescribed
value of the regular part at the chosen test point. -/
theorem exists_actualNormalizedPoleCorrection [IsNoetherianRing R] [Module.Flat R V]
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hf : ∀ q : Ideal R, ∀ [q.IsPrime], actualCochainScalarExact (D C e c hc) q.ResidueField)
    (z : C.X 1) (hz : δ C 1 z = 0) (a : R) :
    ∃ x v, δ C 0 x + c v = z ∧ e x = a := by
  have h := actualFlatCochainExact_of_primeFibres (D C e c hc)
    (actualNormalizedPoleComplex_flat C e c hc hFlat) hf
  have cycle : (D C e c hc).d 1 2 (z, a) = 0 := by
    rw [actualNormalizedPoleComplex_d_one]
    exact hz
  obtain ⟨⟨x, v⟩, hw⟩ := (h.2 0 (z, a)).mp cycle
  change (D C e c hc).d 0 1 (x, v) = (z, a) at hw
  rw [actualNormalizedPoleComplex_d_zero] at hw
  exact ⟨x, v, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

end WP.AlgebraicGeometry
