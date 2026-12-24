import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPrimitiveColumn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableIntegralMatrixExtension

/-! Normalization over a valuation domain detects poles even for redundant generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g n d : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "t" => Spec.algebraMap R K
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t

open IsLocalRing

omit [Algebra R K] in
private theorem map_mulVec {r : ℕ} (f : R →+* K) (J : Matrix (Fin r) (Fin r) R)
    (x : Fin r → R) :
    (fun i => f (J.mulVec x i)) = (J.map f).mulVec (fun i => f (x i)) := by
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul]

variable [IsDomain R] [ValuationRing R] [IsFractionRing R K]

/-- A nonintegral normalized column admits a primitive multiple that survives
the idempotent and remains nonzero over the residue field. -/
theorem exists_primitive_projected_column {r : ℕ} (J : Matrix (Fin r) (Fin r) R)
    (x : Fin r → K) (hx : (J.map (algebraMap R K)).mulVec x = x)
    (h : ¬ ∀ i, x i ∈ Set.range (algebraMap R K)) :
    ∃ c ∈ maximalIdeal R, c ≠ 0 ∧ ∃ b : Fin r → R,
      (∀ i, algebraMap R K (b i) = algebraMap R K c * x i) ∧
      (J.map (algebraMap R (ResidueField R))).mulVec
        (fun i => algebraMap R (ResidueField R) (b i)) ≠ 0 := by
  obtain ⟨c, hc, hn, b, hb, i, hi⟩ := actualValuationColumn_primitive_denominator x h
  have he : J.mulVec b = b := by
    have h1 : (fun i => algebraMap R K (b i)) = (algebraMap R K c) • x := funext hb
    have h2 := map_mulVec (algebraMap R K) J b
    rw [h1, Matrix.mulVec_smul, hx, ← h1] at h2
    exact funext fun j => IsFractionRing.injective R K (congrFun h2 j)
  refine ⟨c, hc, hn, b, hb, ?_⟩
  rw [← map_mulVec, he]
  intro hz
  have hh := congrFun hz i
  simp [hi] at hh

end WP.AlgebraicGeometry.MarkedCurves
