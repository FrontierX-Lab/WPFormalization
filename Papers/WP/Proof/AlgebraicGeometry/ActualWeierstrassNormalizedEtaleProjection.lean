import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassRescaleCoordinateRingNaturality
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Tactic.Ring

/-! The chart with one normalized coefficient is a standard étale root chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace NormalizedProjection

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private def rootPair (a : R) (n : ℕ) (h : IsUnit ((n + 1 : ℕ) : R)) :
    StandardEtalePair R where
  f := X ^ (n + 1) - C a
  monic_f := monic_X_pow_sub_C _ (Nat.succ_ne_zero n)
  g := X
  cond := by
    let v := h.unit
    have hv : (v : R) = ((n + 1 : ℕ) : R) := IsUnit.unit_spec _
    refine ⟨C (↑v⁻¹ : R), 0, n, ?_⟩
    simp only [derivative_sub, derivative_X_pow_succ, derivative_C, sub_zero,
      ← Nat.cast_succ, mul_zero, add_zero]
    rw [mul_right_comm, ← map_mul, ← hv, v.mul_inv, map_one, one_mul]

private theorem root_hasMap (a : R) (n : ℕ) (h : IsUnit ((n + 1 : ℕ) : R)) (v : S) :
    (rootPair a n h).HasMap v ↔ v ^ (n + 1) = algebraMap R S a ∧ IsUnit v := by
  simp only [StandardEtalePair.HasMap, rootPair, map_sub, map_pow, aeval_X, aeval_C,
    sub_eq_zero]

private theorem etale_of_weightedUnit (a : R) (n : ℕ) (h : IsUnit ((n + 1 : ℕ) : R))
    (u : Sˣ) (hu : (u : S) ^ (n + 1) * algebraMap R S a = 1)
    (he : ∀ f : S →ₐ[R] S, f u = (u : S) → f = AlgHom.id R S)
    (hl : ∀ (T : Type) [CommRing T] [Algebra R T] (w : Tˣ),
      (w : T) ^ (n + 1) * algebraMap R T a = 1 → ∃ f : S →ₐ[R] T, f u = (w : T)) :
    Algebra.Etale R S := by
  let P := rootPair a n h
  have hi : (↑u⁻¹ : S) ^ (n + 1) = algebraMap R S a := by
    rw [← Units.val_pow_eq_pow_val] at hu
    rw [Units.eq_inv_of_mul_eq_one_left hu, ← inv_pow, Units.val_pow_eq_pow_val]
  have hv : P.HasMap (↑u⁻¹ : S) :=
    (root_hasMap a n h _).mpr ⟨hi, (u⁻¹).isUnit⟩
  let f := P.lift _ hv
  have hx := (root_hasMap a n h P.X).mp StandardEtalePair.hasMap_X
  let x := hx.2.unit
  have hx' : (x : P.Ring) = P.X := IsUnit.unit_spec _
  have hroot : (↑x⁻¹ : P.Ring) ^ (n + 1) * algebraMap R P.Ring a = 1 := by
    rw [← hx.1, ← hx', ← mul_pow, x.inv_mul, one_pow]
  obtain ⟨j, hj⟩ := hl P.Ring x⁻¹ hroot
  have hf : f P.X = (↑u⁻¹ : S) := P.lift_X _ _
  have hf' : x.map f.toMonoidHom = u⁻¹ := by
    apply Units.ext
    change f (x : P.Ring) = (↑u⁻¹ : S)
    rw [hx', hf]
  have hj' : u.map j.toMonoidHom = x⁻¹ := Units.ext hj
  have hid : f.comp j = AlgHom.id R S := by
    apply he
    rw [AlgHom.comp_apply, hj]
    change (↑((x⁻¹).map f.toMonoidHom) : S) = _
    rw [map_inv, hf', inv_inv]
  have hid' : j.comp f = AlgHom.id R P.Ring := by
    apply StandardEtalePair.hom_ext
    rw [AlgHom.comp_apply, hf, AlgHom.id_apply]
    change (↑((u⁻¹).map j.toMonoidHom) : P.Ring) = _
    rw [map_inv, hj', inv_inv, hx']
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom f j hid hid')

private abbrev first (b : Bool) : R[X] := if b then 1 else X
private abbrev second (b : Bool) : R[X] := if b then X else 1
private abbrev fixed (b : Bool) (A B : R) := if b then A else B
private abbrev other (b : Bool) (A B : R) := if b then B else A
private abbrev last (b : Bool) : ℕ := if b then 6 else 4
private abbrev degree (b : Bool) : ℕ := if b then 3 else 5

variable (b : Bool) (A B : R)

private abbrev Q :=
  actualWeierstrassRescaleCoordinateRing (C A) (C B) (first b) (second b)

private abbrev solutions (T : Type) [CommRing T] [Algebra R[X] T] :=
  actualWeierstrassRescaleCoordinateRing_homEquiv (S := T)
    (C A) (C B) (first b) (second b)

private abbrev u := (solutions b A B (Q b A B) (AlgHom.id _ _)).val

local notation "D" => Q b A B
local notation "w" => u b A B

private theorem equations {T : Type} [CommRing T] [Algebra R T] [Algebra R[X] T]
    [IsScalarTower R R[X] T] (v : Tˣ) :
    ((v : T) ^ 4 * algebraMap R[X] T (C A) = algebraMap R[X] T (first b) ∧
      (v : T) ^ 6 * algebraMap R[X] T (C B) = algebraMap R[X] T (second b)) ↔
    ((v : T) ^ (degree b + 1) * algebraMap R T (fixed b A B) = 1 ∧
      (v : T) ^ last b * algebraMap R T (other b A B) = algebraMap R[X] T X) := by
  cases b <;> simp only [first, second, fixed, other, last, degree, Bool.false_eq_true,
    ite_false, ite_true, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, map_one]
  exact and_comm

private theorem solution_unit {T : Type} [CommRing T] [Algebra R[X] T] (f : D →ₐ[R[X]] T) :
    ((solutions b A B T f).val : T) = f (w : D) := by
  have h := actualWeierstrassRescaleCoordinateRing_homEquiv_naturality
    (C A) (C B) (first b) (second b) f (AlgHom.id _ _)
  rw [AlgHom.comp_id] at h
  exact congrArg (fun v => (v.val : T)) h

private theorem rootProjection [Algebra R D]
    [@IsScalarTower R R[X] D Algebra.toSMul Algebra.toSMul Algebra.toSMul]
    (h : IsUnit ((degree b + 1 : ℕ) : R)) : Algebra.Etale R D := by
  have hw := (equations b A B (T := D) w).mp (solutions b A B D (AlgHom.id _ _)).property
  refine etale_of_weightedUnit (fixed b A B) (degree b) h w hw.1 ?_ ?_
  · intro f hf
    have hX : f (algebraMap R[X] D X) = algebraMap R[X] D X := by
      rw [← hw.2, map_mul, map_pow, hf, f.commutes]
    let c := IsScalarTower.toAlgHom R R[X] D
    have hC : f.comp c = c := Polynomial.algHom_ext hX
    let f' : D →ₐ[R[X]] D :=
      { f.toRingHom with commutes' := fun x => DFunLike.congr_fun hC x }
    have he : f' = AlgHom.id R[X] D := by
      apply (solutions b A B D).injective
      apply Subtype.ext
      apply Units.ext
      rw [solution_unit]
      exact hf
    exact AlgHom.ext fun x => DFunLike.congr_fun he x
  · intro T _ _ v hv
    let c := aeval (R := R) ((v : T) ^ last b * algebraMap R T (other b A B))
    let : Algebra R[X] T := c.toRingHom.toAlgebra
    let : IsScalarTower R R[X] T := IsScalarTower.of_algebraMap_eq fun x => (c.commutes x).symm
    have hx : (v : T) ^ last b * algebraMap R T (other b A B) = algebraMap R[X] T X :=
      (aeval_X _).symm
    let y : ActualWeierstrassWeightedUnits (S := T) (C A) (C B) (first b) (second b) :=
      ⟨v, (equations b A B v).mpr ⟨hv, hx⟩⟩
    let j := (solutions b A B T).symm y
    refine ⟨j.restrictScalars R, ?_⟩
    change j (w : D) = _
    rw [← solution_unit]
    exact congrArg (fun z => (z.val : T)) ((solutions b A B T).apply_symm_apply y)

/-- The original Laurent coefficient equations over the normalized parameter line give
an étale map to the ground scheme, even over a nonreduced ring. -/
theorem etale (h₄ : IsUnit (4 : R)) (h₆ : IsUnit (6 : R)) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R[X] D)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := by
  let : Algebra R D := ((algebraMap R[X] D).comp (algebraMap R R[X])).toAlgebra
  let : @IsScalarTower R R[X] D Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : IsUnit ((degree b + 1 : ℕ) : R) := by
    cases b
    · simpa [degree] using h₆
    · simpa [degree] using h₄
  rw [← Spec.map_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom (algebraMap R D))).mpr
    (RingHom.etale_algebraMap.mpr (rootProjection b A B hu))

end NormalizedProjection

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
