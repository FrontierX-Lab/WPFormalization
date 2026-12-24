import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeThreeTermCechLift
import Mathlib.Algebra.Homology.HomologicalComplex

/-! Exactness of the original bounded flat complex survives tensoring
with an arbitrary coefficient module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℤ)
  (T : Type) [AddCommGroup T] [Module R T]

private abbrev d (n : ℤ) := (C.d n (n + 1)).hom
private abbrev Z (n : ℤ) := LinearMap.ker (d C n)
private abbrev D (n : ℤ) : C.X n →ₗ[R] Z C (n + 1) :=
  (d C n).codRestrict _ fun s =>
    ConcreteCategory.congr_hom (C.d_comp_d n (n + 1) (n + 1 + 1)) s

private theorem ker_D (n : ℤ) : LinearMap.ker (D C n) = Z C n := by
  ext x
  change D C n x = 0 ↔ d C n x = 0
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

private theorem tensor_D (n : ℤ) (x : T ⊗[R] C.X n) :
    ((Z C (n + 1)).subtype.lTensor T) ((D C n).lTensor T x) = (d C n).lTensor T x := by
  change (((Z C (n + 1)).subtype.lTensor T).comp ((D C n).lTensor T)) x = _
  rw [← LinearMap.lTensor_comp]
  rfl

set_option maxHeartbeats 950000 in
-- Descend through the actual cycle submodules, which remain flat at each degree.
/-- Exactness of a bounded-above termwise flat complex persists under
ordinary tensor with any original base module. -/
theorem actualBoundedFlatComplex_lTensor_exact
    (N : ℤ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hExact : ∀ n, Function.Exact (d C n) (d C (n + 1))) :
    ∀ n, Function.Exact ((d C n).lTensor T) ((d C (n + 1)).lTensor T) := by
  have hSurj (n : ℤ) : Function.Surjective (D C n) := by
    intro z
    obtain ⟨x, hx⟩ := (hExact n z.val).mp z.property
    exact ⟨x, Subtype.ext hx⟩
  let FlatCycles (n : ℤ) := Module.Flat R (Z C n) ∧
    Function.Injective ((Z C n).subtype.lTensor T)
  have base (n : ℤ) (hn : N ≤ n) : FlatCycles n := by
    let : Module.Flat R (C.X n) := hFlat n
    let : Module.Flat R (C.X (n + 1)) := hFlat (n + 1)
    have h := hN (n + 1) (by omega)
    have hs : Function.Surjective (d C n) := fun y => ⟨0, h.elim _ _⟩
    exact ⟨actualLinearMap_ker_flat_of_surjective _ hs,
      LinearMap.lTensor_injective_of_exact_of_flat _ hs _
        (Z C n).subtype_injective (d C n).exact_subtype_ker_map T⟩
  have step (n : ℤ) (hn : FlatCycles (n + 1)) : FlatCycles n := by
    let : Module.Flat R (C.X n) := hFlat n
    let : Module.Flat R (Z C (n + 1)) := hn.1
    have hK := ker_D C n
    have hf := actualLinearMap_ker_flat_of_surjective _ (hSurj n)
    refine ⟨hK ▸ hf, ?_⟩
    rw [← hK]
    exact LinearMap.lTensor_injective_of_exact_of_flat _ (hSurj n) _
      (LinearMap.ker (D C n)).subtype_injective (D C n).exact_subtype_ker_map T
  have hCycles (n : ℤ) : FlatCycles n := by
    rcases le_total N n with h | h
    · exact base n h
    · refine Int.leInductionDown (motive := fun a _ => FlatCycles a) (base N le_rfl)
        (fun j _ hj => step (j - 1) (by simpa only [sub_add_cancel] using hj)) n h
  intro n z
  constructor
  · intro hz
    have hz' : (D C (n + 1)).lTensor T z = 0 := by
      apply (hCycles (n + 1 + 1)).2
      rw [tensor_D, hz, map_zero]
    have hs : Function.Exact (Z C (n + 1)).subtype (D C (n + 1)) := by
      rw [← ker_D]
      exact (D C (n + 1)).exact_subtype_ker_map
    have he := lTensor_exact T hs (hSurj (n + 1))
    obtain ⟨u, hu⟩ := (he z).mp hz'
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective T (hSurj n) u
    exact ⟨x, (tensor_D C T n x).symm.trans (by rw [hx, hu])⟩
  · rintro ⟨x, rfl⟩
    have h : (d C (n + 1)).comp (d C n) = 0 :=
      congrArg ModuleCat.Hom.hom (C.d_comp_d n (n + 1) (n + 1 + 1))
    change (((d C (n + 1)).lTensor T).comp ((d C n).lTensor T)) x = _
    rw [← LinearMap.lTensor_comp, h, LinearMap.lTensor_zero]
    rfl

end WP.AlgebraicGeometry
