import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicDerivativeTrace
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.FractionRing

/-! The actual derivative of a reduced monic algebra in characteristic
zero is regular, as witnessed by the genuine fraction coefficient chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsDomain R]

private abbrev F := FractionRing R
private abbrev f : R →+* F (R := R) := algebraMap R (F (R := R))
private abbrev genericMonic (p : R[X]) := p.map f

/-- The actual monic algebra map to the fraction coefficient algebra. -/
def actualMonogenicFractionMap (p : R[X]) : AdjoinRoot p →+* AdjoinRoot (genericMonic p) :=
  AdjoinRoot.map f p (genericMonic p) (dvd_refl _)

omit [IsDomain R] in
@[simp]
theorem actualMonogenicFractionMap_mk (p g : R[X]) :
    actualMonogenicFractionMap p (AdjoinRoot.mk p g) =
      AdjoinRoot.mk (genericMonic p) (g.map f) := by
  rw [← AdjoinRoot.aeval_eq (f := genericMonic p) (g.map f)]
  simp only [actualMonogenicFractionMap, AdjoinRoot.map, AdjoinRoot.lift_mk,
    Polynomial.aeval_def, ← AdjoinRoot.algebraMap_eq, Polynomial.eval₂_map]

omit [IsDomain R] in
/-- Monic remainder does not acquire a new zero after passing to the
fraction coefficient algebra. -/
theorem actualMonogenicFractionMap_injective {p : R[X]} (hp : p.Monic) :
    Function.Injective (actualMonogenicFractionMap p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    rw [actualMonogenicFractionMap_mk, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero]
    exact (Polynomial.map_dvd_map _ (IsFractionRing.injective R _) hp).mp

attribute [local instance] Polynomial.algebra in
/-- A reduced monic algebra has a reduced genuine fraction chart. -/
theorem actualMonogenicFraction_isReduced {p : R[X]} (hp : p.Monic) [IsReduced (AdjoinRoot p)] :
    IsReduced (AdjoinRoot (genericMonic p)) := by
  constructor
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    let M : Submonoid R[X] := (nonZeroDivisors R).map Polynomial.C
    let : IsLocalization M (F (R := R))[X] := Polynomial.isLocalization _ _
    obtain ⟨⟨h, m⟩, hm⟩ := IsLocalization.surj M g
    obtain ⟨s, hs, he⟩ := m.property
    have hClear : g * Polynomial.C (f s) = h.map f := by
      change g * ((m.val : R[X]).map f) = h.map f at hm
      rwa [← he, Polynomial.map_C] at hm
    let q := genericMonic p
    have hEval : AdjoinRoot.mk q g * AdjoinRoot.of q (f s) =
        actualMonogenicFractionMap p (AdjoinRoot.mk p h) := by
      rw [← AdjoinRoot.mk_C, ← map_mul, hClear, actualMonogenicFractionMap_mk]
    have hImg : IsNilpotent (actualMonogenicFractionMap p (AdjoinRoot.mk p h)) := by
      rw [← hEval]
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
    have hNum : IsNilpotent (AdjoinRoot.mk p h) := by
      obtain ⟨n, hn⟩ := hImg
      refine ⟨n, actualMonogenicFractionMap_injective hp ?_⟩
      simpa only [map_pow, map_zero] using hn
    have hs' : f s ≠ 0 := by
      simpa only [map_zero] using ((IsFractionRing.injective R (F (R := R))).ne
        (mem_nonZeroDivisors_iff_ne_zero.mp hs))
    have hUnit : IsUnit (AdjoinRoot.of q (f s)) := (isUnit_iff_ne_zero.mpr hs').map _
    apply hUnit.mul_right_inj.mp
    rw [mul_comm _ (AdjoinRoot.mk (genericMonic p) g), hEval, hNum.eq_zero, map_zero, mul_zero]

/-- The actual derivative in the original reduced monic source algebra
is regular over any characteristic-zero domain. -/
theorem actualMonogenicDerivative_isRegular_of_reduced [CharZero R] {p : R[X]}
    (hp : p.Monic) [IsReduced (AdjoinRoot p)] : IsRegular (AdjoinRoot.mk p p.derivative) := by
  let : IsReduced (AdjoinRoot (genericMonic p)) := actualMonogenicFraction_isReduced hp
  have hUnit : IsUnit (actualMonogenicFractionMap p (AdjoinRoot.mk p p.derivative)) := by
    rw [actualMonogenicFractionMap_mk, ← Polynomial.derivative_map, ← AdjoinRoot.aeval_eq]
    exact actualMonogenicDerivative_isUnit_of_reduced (hp.map f)
  have hf := actualMonogenicFractionMap_injective hp
  constructor
  · intro a b h
    apply hf
    apply hUnit.isRegular.left
    simpa only [map_mul] using congrArg (actualMonogenicFractionMap p) h
  · intro a b h
    apply hf
    apply hUnit.isRegular.right
    simpa only [map_mul] using congrArg (actualMonogenicFractionMap p) h

end WP.AlgebraicGeometry
