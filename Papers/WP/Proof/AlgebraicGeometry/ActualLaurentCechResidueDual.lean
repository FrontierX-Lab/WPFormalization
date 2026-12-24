import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentResiduePairing
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentFiniteProjectiveCechModel

/-! Duals of the actual Laurent difference quotient have genuine finite Laurent
coefficient representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Finsupp

namespace WP.AlgebraicGeometry

variable {R J : Type} [CommRing R]

local notation "L" => (J × ℤ →₀ R)
private abbrev U (J : Type) : Set (J × ℤ) := {i | 0 ≤ i.2}
private abbrev V (J : Type) : Set (J × ℤ) := {i | i.2 ≤ 0}
private abbrev S (D : Set (J × ℤ)) := Finsupp.supported R R D

private def reflection (i : J × ℤ) : J × ℤ := (i.1, -1 - i.2)

private theorem reflection_reflection (i : J × ℤ) : reflection (reflection i) = i := by
  apply Prod.ext
  · rfl
  · change (-1 : ℤ) - (-1 - i.2) = i.2
    omega

/-- The vector Laurent residue pairing pairs each true exponent with its
complementary exponent in the fixed (dt) frame. -/
def actualLaurentCoordinateResidue (a : L) : L →ₗ[R] R :=
  Finsupp.lsum R (fun i => a (reflection i) • LinearMap.id)

@[simp]
theorem actualLaurentCoordinateResidue_single (a : L)
    (i : J × ℤ) (r : R) :
    actualLaurentCoordinateResidue a (single i r) = a (reflection i) * r := by
  rw [actualLaurentCoordinateResidue, Finsupp.lsum_single]
  rfl

private def residueMap : L →ₗ[R] (L →ₗ[R] R) where
  toFun := actualLaurentCoordinateResidue
  map_add' a b := by
    apply Finsupp.lhom_ext
    intro i r
    simp [add_mul]
  map_smul' c a := by
    apply Finsupp.lhom_ext
    intro i r
    simp [smul_eq_mul, mul_assoc]

private theorem residueMap_injective :
    Function.Injective (residueMap (R := R) (J := J)) := by
  intro a b h
  ext i
  have he := DFunLike.congr_fun h (single (reflection i) 1)
  simpa [residueMap, reflection_reflection] using he

private abbrev d (e : L ≃ₗ[R] L) :=
  actualTwoOpenSupportedDifference (U J) (V J) e

/-- The true Laurent vectors annihilating the literal two-open difference. -/
def actualLaurentCechResidueAnnihilator
    (e : L ≃ₗ[R] L) : Submodule R (L) where
  carrier := {a | ∀ v, actualLaurentCoordinateResidue a (d (R := R) (J := J) e v) = 0}
  zero_mem' := by
    intro v
    exact DFunLike.congr_fun (map_zero (residueMap (R := R))) (d e v)
  add_mem' {a b} ha hb := by
    intro v
    change residueMap (a + b) (d (R := R) (J := J) e v) = _
    rw [map_add, LinearMap.add_apply]
    change actualLaurentCoordinateResidue a (d e v) + actualLaurentCoordinateResidue b (d e v) = 0
    rw [ha v, hb v, add_zero]
  smul_mem' c a ha := by
    intro v
    change residueMap (c • a) (d (R := R) (J := J) e v) = _
    rw [map_smul, LinearMap.smul_apply]
    change c • actualLaurentCoordinateResidue a (d e v) = 0
    rw [ha v, smul_zero]

private def descend (e : L ≃ₗ[R] L) :
    actualLaurentCechResidueAnnihilator (R := R) (J := J) e →ₗ[R]
      ((L ⧸ (d (R := R) (J := J) e).range) →ₗ[R] R) where
  toFun a := (d (R := R) (J := J) e).range.liftQ (residueMap a.val) (by
    rintro _ ⟨v, rfl⟩
    exact a.property v)
  map_add' a b := by
    apply LinearMap.ext
    intro m
    obtain ⟨x, rfl⟩ := (d (R := R) (J := J) e).range.mkQ_surjective m
    change residueMap (a.val + b.val) x = residueMap a.val x + residueMap b.val x
    rw [map_add, LinearMap.add_apply]
  map_smul' c a := by
    apply LinearMap.ext
    intro m
    obtain ⟨x, rfl⟩ := (d (R := R) (J := J) e).range.mkQ_surjective m
    change residueMap (c • a.val) x = c • residueMap a.val x
    rw [map_smul, LinearMap.smul_apply]

variable [Finite J]

private theorem unit_bound (e : L ≃ₗ[R] L) :
    ∃ D : ℕ, ∀ (a b : J) (k : ℤ), D < k.natAbs → e.symm (single (a, 0) 1) (b, k) = 0 := by
  classical
  let := Fintype.ofFinite J
  let bound (a : J) := (e.symm (single (a, 0) 1)).support.sup (fun p => p.2.natAbs)
  let D := Finset.univ.sup bound
  refine ⟨D, fun a b k hk => ?_⟩
  by_contra hn
  have hk' := Finsupp.mem_support_iff.mpr hn
  have hb : k.natAbs ≤ bound a :=
    Finset.le_sup (f := fun p : J × ℤ => p.2.natAbs) hk'
  exact (not_le_of_gt hk) (hb.trans (Finset.le_sup (f := bound) (Finset.mem_univ _)))

private theorem quotient_window (e : L ≃ₗ[R] L)
    (hShift : ActualLaurentTransitionShifts (R := R) (J := J) e) :
    ∃ A : Finset (J × ℤ), ∀ i ∉ A, single i (1 : R) ∈ (d (R := R) (J := J) e).range := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨D, hD⟩ := unit_bound e
  let A : Finset (J × ℤ) := Finset.univ ×ˢ Finset.Icc (-(D : ℤ)) (-1)
  refine ⟨A, fun i hi => ?_⟩
  by_cases h : 0 ≤ i.2
  · refine ⟨(-⟨single i 1, Finsupp.single_mem_supported R 1 h⟩, 0), ?_⟩
    simp [d, actualTwoOpenSupportedDifference]
  · have hneg : i.2 < -(D : ℤ) := by
      by_contra hn
      exact hi (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr
        ⟨le_of_not_gt hn, by omega⟩⟩)
    have hPre : e.symm (single i (1 : R)) ∈ S (R := R) (V J) := by
      rw [Finsupp.mem_supported']
      intro a ha
      have hp : 0 < a.2 := by simpa [V] using ha
      change e.symm (single (i.1, i.2) 1) (a.1, a.2) = 0
      rw [hShift.2]
      exact hD i.1 a.1 (a.2 - i.2) (by omega)
    refine ⟨(0, ⟨e.symm (single i 1), hPre⟩), ?_⟩
    simp [d, actualTwoOpenSupportedDifference]

set_option maxHeartbeats 900000 in
-- The finite band bounds the dual's support before the compatible residue lift.
/-- Every ground-linear functional on the actual Laurent Čech cokernel has
a unique representative as a genuine finite Laurent residue annihilator. -/
def actualLaurentCechResidueDualEquiv (e : L ≃ₗ[R] L)
    (hShift : ActualLaurentTransitionShifts (R := R) (J := J) e) :
    actualLaurentCechResidueAnnihilator (R := R) (J := J) e ≃ₗ[R]
      ((L ⧸ (d (R := R) (J := J) e).range) →ₗ[R] R) := by
  classical
  refine LinearEquiv.ofBijective (descend (R := R) (J := J) e) ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply residueMap_injective
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun h ((d (R := R) (J := J) e).range.mkQ x)
  · intro φ
    obtain ⟨A, hA⟩ := quotient_window e hShift
    let ψ := φ.comp (d (R := R) (J := J) e).range.mkQ
    let value (i : J × ℤ) := ψ (single (reflection i) 1)
    have hSupport (i : J × ℤ) (hn : value i ≠ 0) : i ∈ A.image reflection := by
      by_contra hi
      have hi' : reflection i ∉ A := fun hk =>
        hi (Finset.mem_image.mpr ⟨reflection i, hk, reflection_reflection i⟩)
      apply hn
      change φ ((d (R := R) (J := J) e).range.mkQ (single (reflection i) 1)) = 0
      have hzero : (d e).range.mkQ (single (reflection i) 1) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hA _ hi'
      rw [hzero, map_zero]
    let a := Finsupp.onFinset (A.image reflection) value hSupport
    have ha : residueMap a = ψ := by
      apply Finsupp.lhom_ext
      intro i r
      change actualLaurentCoordinateResidue a (single i r) = ψ (single i r)
      rw [actualLaurentCoordinateResidue_single, Finsupp.onFinset_apply]
      change ψ (single (reflection (reflection i)) 1) * r = ψ (single i r)
      rw [reflection_reflection, mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have hv : a ∈ actualLaurentCechResidueAnnihilator (R := R) (J := J) e := by
      intro v
      change residueMap a (d (R := R) (J := J) e v) = 0
      rw [ha]
      change φ ((d (R := R) (J := J) e).range.mkQ (d (R := R) (J := J) e v)) = 0
      have hzero : (d e).range.mkQ (d e v) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨v, rfl⟩
      rw [hzero, map_zero]
    refine ⟨⟨a, hv⟩, ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (d (R := R) (J := J) e).range.mkQ_surjective x
    exact DFunLike.congr_fun ha y

end WP.AlgebraicGeometry
