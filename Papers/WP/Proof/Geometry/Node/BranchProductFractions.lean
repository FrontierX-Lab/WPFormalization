import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteAlgebra
import Mathlib.RingTheory.Localization.FractionRing

/-! The actual product of the branch fraction fields, with both the product
and node scalar maps fixed. First it is the total quotient ring of the product.
-/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite
open scoped nonZeroDivisors WP.Geometry.NodeBranchFinite

variable (K : Type*) [CommRing K] [IsDomain K]

abbrev BranchFractions := FractionRing K[X] × FractionRing K[X]

def fractionInclusion : BranchProduct K →+* BranchFractions K :=
  (algebraMap K[X] (FractionRing K[X])).prodMap (algebraMap K[X] (FractionRing K[X]))

scoped instance branchFractionAlgebra : Algebra (BranchProduct K) (BranchFractions K) :=
  (fractionInclusion K).toAlgebra

def nodeFractionMap : CoordinateRing K →+* BranchFractions K :=
  (fractionInclusion K).comp (branchInclusion K).toRingHom

scoped instance nodeFractionAlgebra : Algebra (CoordinateRing K) (BranchFractions K) :=
  (nodeFractionMap K).toAlgebra

open scoped WP.Geometry.NodeNormalization

omit [IsDomain K] in
@[simp] theorem fraction_algebraMap (p : BranchProduct K) :
    algebraMap (BranchProduct K) (BranchFractions K) p = fractionInclusion K p := rfl

@[simp] theorem node_fraction_algebraMap (a : CoordinateRing K) :
    algebraMap (CoordinateRing K) (BranchFractions K) a = nodeFractionMap K a := rfl

scoped instance nodeBranchFractionTower :
    IsScalarTower (CoordinateRing K) (BranchProduct K) (BranchFractions K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

omit [IsDomain K] in
theorem fractionInclusion_injective : Function.Injective (fractionInclusion K) := by
  intro p q h
  apply Prod.ext
  · exact IsFractionRing.injective K[X] (FractionRing K[X]) (congrArg Prod.fst h)
  · exact IsFractionRing.injective K[X] (FractionRing K[X]) (congrArg Prod.snd h)

theorem nodeFractionMap_injective : Function.Injective (nodeFractionMap K) :=
  (fractionInclusion_injective K).comp (branchInclusion_injective K)

theorem product_regular_iff (p : BranchProduct K) :
    p ∈ (BranchProduct K)⁰ ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  rw [mem_nonZeroDivisors_iff_left]
  constructor
  · intro h
    constructor
    · intro hp
      have hh := congrArg Prod.fst (h (1, 0) (by apply Prod.ext <;> simp [hp]))
      exact one_ne_zero hh
    · intro hp
      have hh := congrArg Prod.snd (h (0, 1) (by apply Prod.ext <;> simp [hp]))
      exact one_ne_zero hh
  · rintro ⟨h1, h2⟩ q hq
    apply Prod.ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst hq)).resolve_left h1
    · exact (mul_eq_zero.mp (congrArg Prod.snd hq)).resolve_left h2

theorem product_isFractionRing : IsFractionRing (BranchProduct K) (BranchFractions K) where
  map_units p := by
    have hp := (product_regular_iff K p).mp p.property
    change IsUnit (algebraMap K[X] (FractionRing K[X]) p.val.1,
      algebraMap K[X] (FractionRing K[X]) p.val.2)
    apply Prod.isUnit_iff.mpr
    constructor
    · apply isUnit_iff_ne_zero.mpr
      simpa only [map_zero] using (IsFractionRing.injective K[X] (FractionRing K[X])).ne hp.1
    · apply isUnit_iff_ne_zero.mpr
      simpa only [map_zero] using (IsFractionRing.injective K[X] (FractionRing K[X])).ne hp.2
  surj z := by
    obtain ⟨⟨n1, d1⟩, h1⟩ := IsLocalization.surj K[X]⁰ z.1
    obtain ⟨⟨n2, d2⟩, h2⟩ := IsLocalization.surj K[X]⁰ z.2
    refine ⟨⟨(n1, n2), ⟨(d1.val, d2.val), ?_⟩⟩, ?_⟩
    · exact (product_regular_iff K _).mpr
        ⟨mem_nonZeroDivisors_iff_ne_zero.mp d1.property,
          mem_nonZeroDivisors_iff_ne_zero.mp d2.property⟩
    · exact Prod.ext h1 h2
  exists_of_eq h := ⟨1, by simpa using fractionInclusion_injective K h⟩

end WP.Geometry.NodeNormalization
