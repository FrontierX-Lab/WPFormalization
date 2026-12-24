import Papers.WP.Proof.Geometry.Node.BranchProductFractions

/-! The actual total quotient ring of the reducible node. Both fractions are
cleared by multiplying each branch numerator and denominator by T, so that
they genuinely descend from compatible pairs in the original node ring. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite
open scoped nonZeroDivisors WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [CommRing K] [IsDomain K]

@[simp] theorem branchInclusion_pair (a : CoordinateRing K) :
    branchInclusion K a = (leftBranch K a, rightBranch K a) := rfl

theorem node_regular_iff (a : CoordinateRing K) :
    a ∈ (CoordinateRing K)⁰ ↔ leftBranch K a ≠ 0 ∧ rightBranch K a ≠ 0 := by
  constructor
  · intro ha
    constructor
    · intro hz
      apply xClass_ne_zero K
      apply (mem_nonZeroDivisors_iff_left.mp ha) (xClass K)
      apply branchInclusion_injective K
      simp [map_mul, hz]
    · intro hz
      apply yClass_ne_zero K
      apply (mem_nonZeroDivisors_iff_left.mp ha) (yClass K)
      apply branchInclusion_injective K
      simp [map_mul, hz]
  · rintro ⟨h1, h2⟩
    rw [mem_nonZeroDivisors_iff_left]
    intro b hb
    apply branchInclusion_injective K
    simp only [branchInclusion_pair, map_zero]
    apply Prod.ext
    · have hh := congrArg (leftBranch K) hb
      rw [map_mul, map_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left h1
    · have hh := congrArg (rightBranch K) hb
      rw [map_mul, map_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left h2

def vanishingPair (p q : K[X]) : CoordinateRing K :=
  (coordinateEquiv K).symm ⟨(X * p, X * q), by simp⟩

theorem branchInclusion_vanishingPair (p q : K[X]) :
    branchInclusion K (vanishingPair K p q) = (X * p, X * q) :=
  congrArg Subtype.val ((coordinateEquiv K).apply_symm_apply ⟨(X * p, X * q), by simp⟩)

theorem vanishingPair_regular (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    vanishingPair K p q ∈ (CoordinateRing K)⁰ := by
  rw [node_regular_iff]
  have h := branchInclusion_vanishingPair K p q
  rw [branchInclusion_pair] at h
  exact ⟨(congrArg Prod.fst h).trans_ne (mul_ne_zero X_ne_zero hp),
    (congrArg Prod.snd h).trans_ne (mul_ne_zero X_ne_zero hq)⟩

theorem node_isFractionRing : IsFractionRing (CoordinateRing K) (BranchFractions K) where
  map_units a := by
    let := product_isFractionRing K
    have ha := (node_regular_iff K a).mp a.property
    have hb : branchInclusion K a ∈ (BranchProduct K)⁰ := by
      rw [product_regular_iff, branchInclusion_pair]
      exact ha
    exact IsLocalization.map_units (BranchFractions K) ⟨branchInclusion K a, hb⟩
  surj z := by
    let := product_isFractionRing K
    obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.surj (BranchProduct K)⁰ z
    have hd := (product_regular_iff K d).mp d.property
    refine ⟨⟨vanishingPair K n.1 n.2,
      ⟨vanishingPair K d.val.1 d.val.2, vanishingPair_regular K _ _ hd.1 hd.2⟩⟩, ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change z.1 * algebraMap K[X] (FractionRing K[X]) d.val.1 =
      algebraMap K[X] (FractionRing K[X]) n.1 at h1
    change z.2 * algebraMap K[X] (FractionRing K[X]) d.val.2 =
      algebraMap K[X] (FractionRing K[X]) n.2 at h2
    change z * fractionInclusion K (branchInclusion K (vanishingPair K _ _)) =
      fractionInclusion K (branchInclusion K (vanishingPair K _ _))
    rw [branchInclusion_vanishingPair, branchInclusion_vanishingPair]
    apply Prod.ext
    · change z.1 * algebraMap K[X] (FractionRing K[X]) (X * d.val.1) =
        algebraMap K[X] (FractionRing K[X]) (X * n.1)
      rw [map_mul, map_mul, mul_left_comm, h1]
    · change z.2 * algebraMap K[X] (FractionRing K[X]) (X * d.val.2) =
        algebraMap K[X] (FractionRing K[X]) (X * n.2)
      rw [map_mul, map_mul, mul_left_comm, h2]
  exists_of_eq h := ⟨1, by simpa using nodeFractionMap_injective K h⟩

def totalQuotientEquiv :
    FractionRing (CoordinateRing K) ≃ₐ[CoordinateRing K] BranchFractions K := by
  let := node_isFractionRing K
  exact IsLocalization.algEquiv (CoordinateRing K)⁰ _ _

@[simp] theorem totalQuotientEquiv_algebraMap (a : CoordinateRing K) :
    totalQuotientEquiv K (algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K)) a) =
      nodeFractionMap K a := (totalQuotientEquiv K).commutes a

end WP.Geometry.NodeNormalization
