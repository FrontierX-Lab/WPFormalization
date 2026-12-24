import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeBoundedCechLift
import Mathlib.Algebra.Module.Projective

/-! Positive exactness of a bounded finite-projective ordered Čech model
over the original local ground is detected on its original closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

private theorem finiteProjective_ker_of_surjective
    {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Projective R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Finite R (LinearMap.ker f) ∧ Module.Projective R (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hs' (y : N) : f (s y) = y := LinearMap.congr_fun hs y
  let r : M →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - s.comp f).codRestrict _ fun x => by
      change f (x - s (f x)) = 0
      rw [map_sub, hs', sub_self]
  have hRet : r.comp (LinearMap.ker f).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val - s (f x.val) = x.val
    rw [x.property, map_zero, sub_zero]
  have hr : Function.Surjective r := fun x => ⟨x.val, LinearMap.congr_fun hRet x⟩
  exact ⟨Module.Finite.of_surjective r hr, Module.Projective.of_split _ r hRet⟩

variable {R : Type} [CommRing R] [IsLocalRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ)

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom
private abbrev Z (n : ℕ) := LinearMap.ker (d C n)
private abbrev D (n : ℕ) := actualCechDifferentialToCycles C n

omit [IsLocalRing R] in
private theorem ker_D_eq (n : ℕ) : LinearMap.ker (D C n) = Z C n := by
  ext x
  change D C n x = 0 ↔ d C n x = 0
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

private theorem tensor_D_apply (n : ℕ)
    (x : IsLocalRing.ResidueField R ⊗[R] C.X n) :
    ((Z C (n + 1)).subtype.lTensor (IsLocalRing.ResidueField R))
      ((D C n).lTensor (IsLocalRing.ResidueField R) x) =
        (d C n).lTensor (IsLocalRing.ResidueField R) x := by
  change (((Z C (n + 1)).subtype.lTensor _).comp ((D C n).lTensor _)) x = _
  rw [← LinearMap.lTensor_comp]
  rfl

set_option maxHeartbeats 1050000 in
-- Downward induction makes the actual cycles finite projective before Nakayama is applied.
/-- Positive exactness of the closed-fibre model forces positive exactness
of a bounded finite-projective complex over the original local ring. -/
theorem actualBoundedFiniteProjectiveCech_positiveExact_of_residue
    (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFinite : ∀ n, Module.Finite R (C.X n))
    (hProjective : ∀ n, Module.Projective R (C.X n))
    (hExact : ∀ n, Function.Exact ((d C n).lTensor (IsLocalRing.ResidueField R))
      ((d C (n + 1)).lTensor (IsLocalRing.ResidueField R))) :
    ∀ n, Function.Exact (d C n) (d C (n + 1)) := by
  let k := IsLocalRing.ResidueField R
  let I (n : ℕ) := Module.Projective R (Z C (n + 1)) ∧ Function.Surjective (D C n)
  have base (j : ℕ) (hj : N ≤ j) : I j := by
    let h := hN (j + 1) (by omega)
    let : Subsingleton (Z C (j + 1)) := ⟨fun x y => Subtype.ext (h.elim _ _)⟩
    let : Module.Free R (Z C (j + 1)) := Module.Free.of_subsingleton R _
    exact ⟨Module.Projective.of_free, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  have step (j : ℕ) (hj : I (j + 1)) : I j := by
    let : Module.Projective R (C.X (j + 1)) := hProjective _
    let : Module.Finite R (C.X (j + 1)) := hFinite _
    let : Module.Projective R (Z C (j + 2)) := hj.1
    let : Module.Flat R (Z C (j + 2)) := Module.Flat.of_projective
    have hker := ker_D_eq C (j + 1)
    have hZ := finiteProjective_ker_of_surjective (D C (j + 1)) hj.2
    let : Module.Finite R (Z C (j + 1)) := hker ▸ hZ.1
    let hProj : Module.Projective R (Z C (j + 1)) := hker ▸ hZ.2
    have hi : Function.Injective ((Z C (j + 1)).subtype.lTensor k) := by
      rw [← hker]
      exact LinearMap.lTensor_injective_of_exact_of_flat _ hj.2 _
        (LinearMap.ker (D C (j + 1))).subtype_injective
        (D C (j + 1)).exact_subtype_ker_map k
    have hw (w : k ⊗[R] Z C (j + 1)) :
        (d C (j + 1)).lTensor k ((Z C (j + 1)).subtype.lTensor k w) = 0 := by
      change (((d C (j + 1)).lTensor k).comp ((Z C (j + 1)).subtype.lTensor k)) w = _
      rw [← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
      rfl
    have hSurj : Function.Surjective ((D C j).lTensor k) := by
      intro w
      obtain ⟨v, hv⟩ := (hExact j _).mp (hw w)
      exact ⟨v, hi ((tensor_D_apply C j v).trans hv)⟩
    exact ⟨hProj, actualLinearMap_surjective_of_residueSurjective (D C j) hSurj⟩
  intro n y
  have h : I n := by
    rcases le_total N n with hn | hn
    · exact base n hn
    · exact Nat.decreasingInduction (motive := fun j _ => I j) (fun j _ => step j)
        (base N le_rfl) hn
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := h.2 ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (C.d_comp_d n (n + 1) (n + 2)) x

end WP.AlgebraicGeometry
