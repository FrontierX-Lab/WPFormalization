import Papers.WP.Proof.AlgebraicGeometry.ActualPrimitiveProjectedColumn

/-! Detect denominators by specializing one actual logarithmic power section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g n d : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "t" => Spec.algebraMap R K
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t

open IsLocalRing

section Scalar

variable {T : Type} [CommRing T] {r : ℕ}

private theorem pull_combination [Algebra R T] (s : Fin r → ringOf F) (b : Fin r → R) :
    pull F (Spec.algebraMap R T) (∑ i, b i • s i) =
      ∑ i, algebraMap R T (b i) • pull F (Spec.algebraMap R T) (s i) := by
  unfold Spec.algebraMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, pull_algebraMap F (algebraMap R T) (b i)]

end Scalar

/-- Under transport, an integral multiple by a nonunit has zero special section. -/
def stablePowerReduction [IsLocalRing R] (a : U ≅ W) (d : ℕ) : Prop :=
  ∀ x ∈ actualStablePowerPiece F d, ∀ y ∈ actualStablePowerPiece G d,
    ∀ c ∈ maximalIdeal R, c ≠ 0 →
    pull G t y = algebraMap R K c • forward a (pull F t x) →
    pull G (Spec.algebraMap R (ResidueField R)) y = 0

variable [IsDomain R] [ValuationRing R] [IsFractionRing R K]

theorem stableTransportIntegral_of_reduction (a : U ≅ W)
    (h : ∃ m, ∀ d, m ≤ d → stablePowerReduction F G a d) :
    stableTransportIntegral F G a := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun d hd u v i j => ?_⟩
  let M := actualStablePowerNormalizedMatrix F G u v a
  let w := fun i => M i j
  have hw : (v.projector.map (algebraMap R K)).mulVec w = w :=
    (existsUnique_actualStablePowerNormalizedMatrix F G u v a).choose_spec.1.2 j
  by_contra hi
  obtain ⟨c,hc,hn,b,hb,hne⟩ := exists_primitive_projected_column v.projector w hw
    (fun hh => hi (hh i))
  let y := ∑ k, b k • v.sections k
  have hy : y ∈ actualStablePowerPiece G d := by
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (v.valid.2.1 k)
  apply hne
  have hh := hm d hd (u.sections j) (u.valid.2.1 j) y hy c hc hn
  refine ((v.valid.2.2.2 (ResidueField R)).2 (fun i => algebraMap R (ResidueField R) (b i))).mp ?_
  rw [← pull_combination G v.sections b]
  unfold y at hh
  refine (hh ?_).trans ?_
  swap
  · rfl
  rw [pull_combination G,
    actualStablePowerNormalizedMatrix_records F G u v a j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb, mul_smul]
  exact congrArg (algebraMap R K c • ·) (Algebra.smul_def (w k) _)

end WP.AlgebraicGeometry.MarkedCurves
