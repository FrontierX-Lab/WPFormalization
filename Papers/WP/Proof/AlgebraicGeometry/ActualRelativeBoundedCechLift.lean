import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeThreeTermCechLift
import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentResidueSurjectivity
import Mathlib.Algebra.Homology.HomologicalComplex

/-! Degree-zero residue cycles of an actual bounded flat complex lift
when its original positive cohomology is finite and its residue complex is exact
in positive degrees. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ)

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom
private abbrev Z (n : ℕ) := LinearMap.ker (d C n)

private theorem d_comp_d (n : ℕ) (x : C.X n) : d C (n + 1) (d C n x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d n (n + 1) (n + 2)) x

/-- The differential with its codomain in the original cycles. -/
def actualCechDifferentialToCycles (n : ℕ) : C.X n →ₗ[R] Z C (n + 1) :=
  actualCechTruncatedDifferential (d C n) (d C (n + 1)) (d_comp_d C n)

private abbrev D (n : ℕ) := actualCechDifferentialToCycles C n

private theorem ker_differentialToCycles (n : ℕ) : LinearMap.ker (D C n) = Z C n := by
  ext x
  change D C n x = 0 ↔ d C n x = 0
  constructor
  · exact congrArg Subtype.val
  · intro hx
    apply Subtype.ext
    exact hx

private theorem tensor_differentialToCycles (T : Type) [AddCommGroup T] [Module R T]
    (n : ℕ) (x : T ⊗[R] C.X n) :
    ((Z C (n + 1)).subtype.lTensor T) ((D C n).lTensor T x) = (d C n).lTensor T x := by
  change (((Z C (n + 1)).subtype.lTensor T).comp ((D C n).lTensor T)) x = _
  rw [← LinearMap.lTensor_comp]
  rfl

private theorem positiveCyclePreparation [IsLocalRing R]
    (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hDetect : ∀ n, Function.Surjective ((D C n).lTensor (IsLocalRing.ResidueField R)) →
      Function.Surjective (D C n))
    (hExact : ∀ n, Function.Exact ((d C n).lTensor (IsLocalRing.ResidueField R))
      ((d C (n + 1)).lTensor (IsLocalRing.ResidueField R)))
    (j : ℕ) : Module.Flat R (Z C (j + 1)) ∧
      Function.Injective ((Z C (j + 1)).subtype.lTensor (IsLocalRing.ResidueField R)) ∧
      Function.Surjective (D C j) := by
  let k := IsLocalRing.ResidueField R
  let I (n : ℕ) := Module.Flat R (Z C (n + 1)) ∧
    Function.Injective ((Z C (n + 1)).subtype.lTensor k) ∧ Function.Surjective (D C n)
  have base (n : ℕ) (hn : N ≤ n) : I n := by
    let : Module.Flat R (C.X (n + 1)) := hFlat _
    let : Module.Flat R (C.X (n + 2)) := hFlat _
    have h₂ := hN (n + 2) (by omega)
    have hs : Function.Surjective (d C (n + 1)) := fun y => ⟨0,h₂.elim _ _⟩
    have h₁ := hN (n + 1) (by omega)
    exact ⟨actualLinearMap_ker_flat_of_surjective _ hs,
      LinearMap.lTensor_injective_of_exact_of_flat _ hs _ (Z C (n + 1)).subtype_injective
        (d C (n + 1)).exact_subtype_ker_map k,
      fun y => ⟨0,Subtype.ext (h₁.elim _ _)⟩⟩
  have step (n : ℕ) (hn : I (n + 1)) : I n := by
    let : Module.Flat R (C.X (n + 1)) := hFlat _
    let : Module.Flat R (Z C (n + 2)) := hn.1
    have hk := ker_differentialToCycles C (n + 1)
    have hf : Module.Flat R (Z C (n + 1)) :=
      hk ▸ actualLinearMap_ker_flat_of_surjective (D C (n + 1)) hn.2.2
    have hi : Function.Injective ((Z C (n + 1)).subtype.lTensor k) := by
      rw [← hk]
      exact LinearMap.lTensor_injective_of_exact_of_flat _ hn.2.2 _
        (LinearMap.ker (D C (n + 1))).subtype_injective
        (D C (n + 1)).exact_subtype_ker_map k
    have hw (w : k ⊗[R] Z C (n + 1)) :
        (d C (n + 1)).lTensor k ((Z C (n + 1)).subtype.lTensor k w) = 0 := by
      change (((d C (n + 1)).lTensor k).comp ((Z C (n + 1)).subtype.lTensor k)) w = _
      rw [← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
      rfl
    have hSurj : Function.Surjective ((D C n).lTensor k) := by
      intro w
      obtain ⟨v,hv⟩ := (hExact n _).mp (hw w)
      exact ⟨v,hi ((tensor_differentialToCycles C k n v).trans hv)⟩
    exact ⟨hf, hi, hDetect n hSurj⟩
  rcases le_total N j with hj | hj
  · exact base j hj
  · exact Nat.decreasingInduction (motive := fun n _ => I n) (fun n _ => step n)
      (base N le_rfl) hj

/-- Positive exactness descends through the original bounded flat Čech terms.
Consequently every original closed-fibre degree-zero cycle is the reduction
of an original degree-zero cycle. -/
theorem exists_actualBoundedCechCycleLift [IsLocalRing R]
    (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hFinite : ∀ n, Module.Finite R ((Z C (n + 1)) ⧸ LinearMap.range (D C n)))
    (hExact : ∀ n, Function.Exact ((d C n).lTensor (IsLocalRing.ResidueField R))
      ((d C (n + 1)).lTensor (IsLocalRing.ResidueField R)))
    (z : LinearMap.ker ((d C 0).lTensor (IsLocalRing.ResidueField R))) :
    ∃ x : Z C 0, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x.val = z.val := by
  let k := IsLocalRing.ResidueField R
  obtain ⟨hFlat₀, hInj₀, hSurj₀⟩ := positiveCyclePreparation C N hN hFlat
    (fun n h => by
      let : Module.Finite R ((Z C (n + 1)) ⧸ LinearMap.range (D C n)) := hFinite n
      exact actualLinearMap_surjective_of_residueSurjective (D C n) h) hExact 0
  let : Module.Flat R (Z C 1) := hFlat₀
  let : Module.Finite R ((Z C 1) ⧸ LinearMap.range (D C 0)) := hFinite 0
  let v : LinearMap.ker ((D C 0).lTensor k) :=
    ⟨z.val,hInj₀ ((tensor_differentialToCycles C k 0 z.val).trans (by rw [z.property,map_zero]))⟩
  obtain ⟨x,hx⟩ := liftRelativeCechCycle_of_residueSurjective (D C 0)
    (LinearMap.lTensor_surjective k hSurj₀) v
  exact ⟨⟨x.val,congrArg Subtype.val x.property⟩,hx⟩

/-- Positive residue exactness gives positive exactness of the original
bounded flat complex when its actual positive cohomology modules are finite. -/
theorem actualBoundedCech_positiveExact_of_finite_residue [IsLocalRing R]
    (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hFinite : ∀ n, Module.Finite R ((Z C (n + 1)) ⧸ LinearMap.range (D C n)))
    (hExact : ∀ n, Function.Exact ((d C n).lTensor (IsLocalRing.ResidueField R))
      ((d C (n + 1)).lTensor (IsLocalRing.ResidueField R))) :
    ∀ n, Function.Exact (d C n) (d C (n + 1)) := by
  intro n y
  have h := positiveCyclePreparation C N hN hFlat
    (fun j hj => by
      let : Module.Finite R ((Z C (j + 1)) ⧸ LinearMap.range (D C j)) := hFinite j
      exact actualLinearMap_surjective_of_residueSurjective (D C j) hj) hExact n
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := h.2.2 ⟨y, hy⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨x, rfl⟩
    exact d_comp_d C n x

/-- In a bounded flat complex over a local ring with nilpotent maximal
ideal, positive residue exactness forces the original positive
cohomology modules to vanish. -/
theorem actualBoundedCech_positiveCohomology_subsingleton_of_nilpotent [IsLocalRing R]
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hExact : ∀ n, Function.Exact ((d C n).lTensor (IsLocalRing.ResidueField R))
      ((d C (n + 1)).lTensor (IsLocalRing.ResidueField R)))
    (n : ℕ) : Subsingleton ((Z C (n + 1)) ⧸ LinearMap.range (D C n)) := by
  have h := positiveCyclePreparation C N hN hFlat
    (fun j hj => actualLinearMap_surjective_of_nilpotent_residueSurjective (D C j) hNil hj)
    hExact n
  apply not_nontrivial_iff_subsingleton.mp
  intro hQ
  exact (Submodule.Quotient.nontrivial_iff.mp hQ)
    (LinearMap.range_eq_top.mpr h.2.2)

end WP.AlgebraicGeometry
