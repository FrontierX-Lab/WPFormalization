import Papers.WP.Proof.Analysis.Cohomology.ActualRealContinuousWedge
import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorCoordinateDifferential
import Papers.WP.Proof.Analysis.Cohomology.ActualExteriorCoordinateLeibniz
import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorHomogeneousCommute

/-! The exterior derivative obeys the graded Leibniz rule for the actual
real shuffle wedge in every degree of the finite-dimensional Euclidean model. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.Geometry.Cohomology

private abbrev Chart (d : ℕ) := Fin d → ℝ
private abbrev ChartForm (d n : ℕ) := (Chart d) [⋀^Fin n]→L[ℝ] ℝ
private abbrev ChartCovectors (d : ℕ) := Module.Dual ℝ (Chart d)

private def inExteriorPower (d n : ℕ) :
    ChartForm d n →ₗ[ℝ] (⋀[ℝ]^n (ChartCovectors d)) :=
  (actualRealExteriorCovectorPairing n).symm.toLinearMap.comp
    ContinuousAlternatingMap.toAlternatingMapLinear

private def exteriorValue (d n : ℕ) :
    ChartForm d n →ₗ[ℝ] ExteriorAlgebra ℝ (ChartCovectors d) :=
  (Submodule.subtype _).comp (inExteriorPower d n)

private theorem exteriorValue_injective (d n : ℕ) : Function.Injective (exteriorValue d n) :=
  Subtype.val_injective.comp
    ((actualRealExteriorCovectorPairing n).symm.injective.comp
      ContinuousAlternatingMap.toAlternatingMap_injective)

private theorem exteriorRead_inExteriorPower {d n : ℕ} (a : ChartForm d n) :
    actualRealExteriorRead n (inExteriorPower d n a) = a.toAlternatingMap :=
  (actualRealExteriorCovectorPairing n).apply_symm_apply _

private theorem exteriorValue_cast {d n m : ℕ} (h : n = m) (a : ChartForm d n) :
    exteriorValue d m (h ▸ a) = exteriorValue d n a := by
  cases h
  rfl

private theorem exteriorValue_units_smul {d n : ℕ} (u : ℤˣ) (a : ChartForm d n) :
    exteriorValue d n (u • a) = u • exteriorValue d n a := by
  simp only [Units.smul_def, map_zsmul]

private theorem exteriorValue_wedge {d p q : ℕ} (a : ChartForm d p) (b : ChartForm d q) :
    exteriorValue d (p + q) (actualRealContinuousWedge p q a b) =
      exteriorValue d p a * exteriorValue d q b := by
  have h : inExteriorPower d (p + q) (actualRealContinuousWedge p q a b) =
      DirectSum.gMulLHom ℝ (fun n : ℕ => ⋀[ℝ]^n (ChartCovectors d))
        (inExteriorPower d p a) (inExteriorPower d q b) := by
    apply (actualRealExteriorCovectorPairing (p + q)).injective
    change actualRealExteriorRead (p + q) _ = actualRealExteriorRead (p + q) _
    rw [exteriorRead_inExteriorPower, ← actualRealExteriorRead_product,
      exteriorRead_inExteriorPower, exteriorRead_inExteriorPower]
    exact actualRealContinuousWedge_toAlternatingMap a b
  exact congrArg Subtype.val h

/-- The actual shuffle wedge is associative on the Euclidean model, with
the degree transport determined by natural-number addition. -/
theorem actualRealContinuousWedge_assoc {d p q r : ℕ}
    (a : ChartForm d p) (b : ChartForm d q) (c : ChartForm d r) :
    (Nat.add_assoc p q r ▸
      actualRealContinuousWedge (p + q) r (actualRealContinuousWedge p q a b) c) =
      actualRealContinuousWedge p (q + r) a (actualRealContinuousWedge q r b c) := by
  apply exteriorValue_injective d (p + (q + r))
  rw [exteriorValue_cast, exteriorValue_wedge, exteriorValue_wedge,
    exteriorValue_wedge, exteriorValue_wedge, mul_assoc]

/-- The signed commutation relation on the same actual shuffle wedge. -/
theorem actualRealContinuousWedge_comm {d p q : ℕ} (a : ChartForm d p) (b : ChartForm d q) :
    (Nat.add_comm p q ▸ actualRealContinuousWedge p q a b) =
      ((-1 : ℤˣ) ^ (q * p)) • actualRealContinuousWedge q p b a := by
  apply exteriorValue_injective d (q + p)
  rw [exteriorValue_cast, exteriorValue_units_smul, exteriorValue_wedge, exteriorValue_wedge]
  exact actualRealExterior_homogeneous_commute (inExteriorPower d p a) (inExteriorPower d q b)

/-- The constant real unit regarded as an actual zero-form. -/
def actualRealContinuousFormOne (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E [⋀^Fin 0]→L[ℝ] ℝ := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1

private theorem exteriorValue_one (d : ℕ) :
    exteriorValue d 0 (actualRealContinuousFormOne (Chart d)) = 1 := by
  let v : Fin 0 → ChartCovectors d := Fin.elim0
  have h : inExteriorPower d 0 (actualRealContinuousFormOne (Chart d)) =
      exteriorPower.ιMulti ℝ 0 v := by
    apply (actualRealExteriorCovectorPairing 0).injective
    change actualRealExteriorRead 0
      (inExteriorPower d 0 (actualRealContinuousFormOne (Chart d))) = _
    rw [exteriorRead_inExteriorPower]
    apply AlternatingMap.ext
    intro u
    change 1 = actualRealExteriorCovectorPairing 0 (exteriorPower.ιMulti ℝ 0 v) u
    rw [actualRealExteriorCovectorPairing_ιMulti, Matrix.det_isEmpty]
  change (inExteriorPower d 0 (actualRealContinuousFormOne (Chart d))).val = 1
  exact (congrArg Subtype.val h).trans (ExteriorAlgebra.ιMulti_zero_apply v)

/-- The constant zero-form `1` is the left unit for the actual wedge. -/
theorem actualRealContinuousWedge_one_left {d n : ℕ} (a : ChartForm d n) :
    (Nat.zero_add n ▸
      actualRealContinuousWedge 0 n (actualRealContinuousFormOne (Chart d)) a) = a := by
  apply exteriorValue_injective d n
  rw [exteriorValue_cast, exteriorValue_wedge, exteriorValue_one, one_mul]

/-- The constant zero-form `1` is the right unit for the actual wedge. -/
theorem actualRealContinuousWedge_one_right {d n : ℕ} (a : ChartForm d n) :
    actualRealContinuousWedge n 0 a (actualRealContinuousFormOne (Chart d)) = a := by
  apply exteriorValue_injective d n
  calc
    _ = exteriorValue d n a * exteriorValue d 0 (actualRealContinuousFormOne (Chart d)) :=
      exteriorValue_wedge a (actualRealContinuousFormOne (Chart d))
    _ = _ := by rw [exteriorValue_one, mul_one]

private theorem exteriorValue_extDeriv {d n : ℕ} (α : Chart d → ChartForm d n) (x : Chart d) :
    exteriorValue d (n + 1) (extDeriv α x) =
      ∑ i : Fin d, ExteriorAlgebra.ι ℝ (LinearMap.proj i) *
        exteriorValue d n (fderiv ℝ α x (Pi.single i 1)) := by
  have h : inExteriorPower d (n + 1) (extDeriv α x) =
      ∑ i : Fin d, actualRealExteriorPrepend (LinearMap.proj i) n
        (inExteriorPower d n (fderiv ℝ α x (Pi.single i 1))) := by
    apply (actualRealExteriorCovectorPairing (n + 1)).injective
    change actualRealExteriorRead (n + 1) _ = actualRealExteriorRead (n + 1) _
    rw [exteriorRead_inExteriorPower]
    exact (actualRealExteriorRead_coordinateDifferential α x).symm
  change ((inExteriorPower d (n + 1) (extDeriv α x)) : ExteriorAlgebra ℝ (ChartCovectors d)) = _
  rw [h, Submodule.coe_sum]
  simp only [actualRealExteriorPrepend_coe, exteriorValue, LinearMap.comp_apply,
    Submodule.subtype_apply]

set_option maxHeartbeats 1400000 in
-- Follow the exact degree casts while comparing underlying covectors in the exterior algebra.
/-- The genuine all-degree exterior Leibniz identity on the real Euclidean model.
The wedge is the bounded continuous lift of Mathlib's actual shuffle operation. -/
theorem actualReal_extDeriv_continuousWedge {d p q : ℕ}
    (α : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin p]→L[ℝ] ℝ)
    (β : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin q]→L[ℝ] ℝ) {x : Fin d → ℝ}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y => actualRealContinuousWedge p q (α y) (β y)) x =
      (Nat.add_right_comm p 1 q ▸ actualRealContinuousWedge (p + 1) q (extDeriv α x) (β x)) +
        ((-1 : ℤˣ) ^ p) • actualRealContinuousWedge p (q + 1) (α x) (extDeriv β x) := by
  apply exteriorValue_injective d (p + q + 1)
  rw [map_add, exteriorValue_units_smul, exteriorValue_cast,
    exteriorValue_wedge]
  change _ = _ + ((-1 : ℤˣ) ^ p) • exteriorValue d (p + (q + 1))
    (actualRealContinuousWedge p (q + 1) (α x) (extDeriv β x))
  rw [exteriorValue_wedge (α x) (extDeriv β x),
    exteriorValue_extDeriv, exteriorValue_extDeriv, exteriorValue_extDeriv]
  have hProd (i : Fin d) : exteriorValue d (p + q)
        (fderiv ℝ (fun y => actualRealContinuousWedge p q (α y) (β y)) x (Pi.single i 1)) =
      exteriorValue d p (fderiv ℝ α x (Pi.single i 1)) * exteriorValue d q (β x) +
        exteriorValue d p (α x) * exteriorValue d q (fderiv ℝ β x (Pi.single i 1)) := by
    rw [actualRealContinuousWedge_fderiv_apply α β hα hβ, map_add,
      exteriorValue_wedge, exteriorValue_wedge, add_comm]
  simp only [hProd]
  exact actualExteriorCoordinate_leibniz (fun i : Fin d => LinearMap.proj i)
    (inExteriorPower d p (α x)) (exteriorValue d q (β x))
    (fun i => exteriorValue d p (fderiv ℝ α x (Pi.single i 1)))
    (fun i => exteriorValue d q (fderiv ℝ β x (Pi.single i 1)))

end WP.Geometry.Cohomology
