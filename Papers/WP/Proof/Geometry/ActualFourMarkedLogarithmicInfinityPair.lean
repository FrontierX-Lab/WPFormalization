import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicFirstCartierRegular
import Batteries.Tactic.OpenPrivate

/-! The complementary sections have no common zeros on either original
infinity chart of any of the three parameter patches. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry Polynomial
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole

namespace WP.Geometry.GlobalConormal

open private firstCoefficient_infinity infinityFirst
  from Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicFirstCartierRegular

variable (K : Type) [Field K]

private abbrev P := Polynomial (markedBaseRing K)

private theorem span_eq_top_of_affine_unit_coordinate {R : Type} [CommRing R]
    (I : Ideal R) (q u z : R) (hu : IsUnit u)
    (hz : u * z ∈ I) (h₁ : q * z - 1 ∈ I) : I = ⊤ := by
  have hz' := (Ideal.unit_mul_mem_iff_mem I hu).mp hz
  have hOne := I.sub_mem (I.mul_mem_left q hz') h₁
  apply I.eq_top_iff_one.mpr
  simpa only [sub_sub_cancel] using hOne

/-- The original chart coefficient, read in the actual polynomial ring
of the X or Y infinity chart. -/
def complementaryLogInfinityCoefficient (i : Fin 3) (b l : Bool) : P K := by
  cases l
  · exact (Scheme.ΓSpecIso (nativeRing K 0)).hom
      ((nativeSectionsIso K 0).hom (markedLogLinearCoefficient K
        (complementaryLogPatchForms K i b) 0))
  · exact (Scheme.ΓSpecIso (nativeRing K 1)).hom
      ((nativeSectionsIso K 1).hom (markedLogLinearCoefficient K
        (complementaryLogPatchForms K i b) 1))

set_option maxHeartbeats 1000000 in
-- The original native coordinate comparisons retain their polynomial ring instances.
private theorem complementaryLogInfinityCoefficient_readout (i : Fin 3) (b l : Bool) :
    complementaryLogInfinityCoefficient K i b l =
      let t := C (markedParameter K)
      let z : P K := X
      if l then
        if b then ![1 - t * z, 1 - z, (1 - t) * z] i
        else ![t * z - t * z ^ 2, z - t * z ^ 2, (t + 1) * z - t * z ^ 2 - 1] i
      else
        if b then ![t * z ^ 2 - t * z, t * z ^ 2 - z, (1 - t) * z] i
        else ![t * z - 1, z - 1, (t + 1) * z - t * z ^ 2 - 1] i := by
  let t : P K := C (markedParameter K)
  let z : P K := X
  let c (a : markedBaseRing K) : P K := C a
  let s := markedParameter K
  cases b
  · cases l
    · have h := firstCoefficient_infinity K false i
      change complementaryLogInfinityCoefficient K i false false = infinityFirst K false i at h
      rw [h]
      fin_cases i
      · change -1 + t * z = t * z - 1
        ring
      · change -1 + z = z - 1
        ring
      · change -1 - t * z ^ 2 + (t + 1) * z = (t + 1) * z - t * z ^ 2 - 1
        ring
    · have h := firstCoefficient_infinity K true i
      change complementaryLogInfinityCoefficient K i false true = infinityFirst K true i at h
      rw [h]
      fin_cases i
      · rfl
      · rfl
      · change -1 - t * z ^ 2 + (t + 1) * z = (t + 1) * z - t * z ^ 2 - 1
        ring
  · cases l
    · change (Scheme.ΓSpecIso (nativeRing K 0)).hom
        ((nativeSectionsIso K 0).hom (markedLogLinearCoefficient K
          (complementaryLogPatchForms K i true) 0)) = _
      rw [markedLogLinearCoefficient_native, Fin.sum_univ_three]
      fin_cases i
      · have h : c 0 * 1 + c 1 * (t * z ^ 2) + c (-s) * z = t * z ^ 2 - t * z := by
          simp [c, s, t, sub_eq_add_neg]
        exact h
      · have h : c 0 * 1 + c 1 * (t * z ^ 2) + c (-1) * z = t * z ^ 2 - z := by
          simp [c, sub_eq_add_neg]
        exact h
      · have h : c 0 * 1 + c 0 * (t * z ^ 2) + c (1 - s) * z = (1 - t) * z := by
          simp [c, s, t]
        exact h
    · change (Scheme.ΓSpecIso (nativeRing K 1)).hom
        ((nativeSectionsIso K 1).hom (markedLogLinearCoefficient K
          (complementaryLogPatchForms K i true) 1)) = _
      rw [markedLogLinearCoefficient_native, Fin.sum_univ_three]
      fin_cases i
      · have h : c 0 * (t * z ^ 2) + c 1 * 1 + c (-s) * z = 1 - t * z := by
          simp [c, s, t, sub_eq_add_neg]
        exact h
      · have h : c 0 * (t * z ^ 2) + c 1 * 1 + c (-1) * z = 1 - z := by
          simp [c, sub_eq_add_neg]
        exact h
      · have h : c 0 * (t * z ^ 2) + c 0 * 1 + c (1 - s) * z = (1 - t) * z := by
          simp [c, s, t]
        exact h

private theorem span_eq_top_reflected {R : Type} [CommRing R] (t z : R) (hT : IsUnit (t - 1)) :
    Ideal.span {(t + 1) * z - t * z ^ 2 - 1, (1 - t) * z} = ⊤ := by
  let I : Ideal R := Ideal.span {(t + 1) * z - t * z ^ 2 - 1, (1 - t) * z}
  have hA : (t + 1) * z - t * z ^ 2 - 1 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hB : (1 - t) * z ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply span_eq_top_of_affine_unit_coordinate I (t + 1 - t * z) (1 - t) z
    (by simpa only [neg_sub] using hT.neg) hB
  convert hA using 1
  ring

/-- The two sections do not meet on the actual two homogeneous infinity
charts, in any original base patch. -/
theorem complementaryLogPatchForms_span_infinity (i : Fin 3) (l : Bool) :
    Ideal.span {complementaryLogInfinityCoefficient K i false l,
      complementaryLogInfinityCoefficient K i true l} = ⊤ := by
  let t : P K := C (markedParameter K)
  let z : P K := X
  have hT : IsUnit (t - 1) := by
    have h := (markedParameter_sub_one_unit K).map
      (algebraMap (markedBaseRing K) (P K))
    rwa [map_sub, map_one] at h
  rw [complementaryLogInfinityCoefficient_readout, complementaryLogInfinityCoefficient_readout]
  cases l
  · fin_cases i
    · change Ideal.span {t * z - 1, t * z ^ 2 - t * z} = ⊤
      let I : Ideal (P K) := Ideal.span {t * z - 1, t * z ^ 2 - t * z}
      have hA : t * z - 1 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      have hB : t * z ^ 2 - t * z ∈ I :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      apply span_eq_top_of_affine_unit_coordinate I t (t - 1) z hT _ hA
      rw [show (t - 1) * z = z * (t * z - 1) - (t * z ^ 2 - t * z) by ring]
      exact I.sub_mem (I.mul_mem_left z hA) hB
    · change Ideal.span {z - 1, t * z ^ 2 - z} = ⊤
      let I : Ideal (P K) := Ideal.span {z - 1, t * z ^ 2 - z}
      have hA : z - 1 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      have hB : t * z ^ 2 - z ∈ I :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      apply I.eq_top_of_isUnit_mem _ hT
      rw [show t - 1 = t * z ^ 2 - z - (t * z + t - 1) * (z - 1) by ring]
      exact I.sub_mem hB (I.mul_mem_left (t * z + t - 1) hA)
    · exact span_eq_top_reflected t z hT
  · fin_cases i
    · change Ideal.span {t * z - t * z ^ 2, 1 - t * z} = ⊤
      let I : Ideal (P K) := Ideal.span {t * z - t * z ^ 2, 1 - t * z}
      have hA : t * z - t * z ^ 2 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      have hB : 1 - t * z ∈ I :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hB' : t * z - 1 ∈ I := by simpa only [neg_sub] using I.neg_mem hB
      apply span_eq_top_of_affine_unit_coordinate I t (t - 1) z hT _ hB'
      rw [show (t - 1) * z = (t * z - t * z ^ 2) - z * (1 - t * z) by ring]
      exact I.sub_mem hA (I.mul_mem_left z hB)
    · change Ideal.span {z - t * z ^ 2, 1 - z} = ⊤
      let I : Ideal (P K) := Ideal.span {z - t * z ^ 2, 1 - z}
      have hA : z - t * z ^ 2 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      have hB : 1 - z ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      apply I.eq_top_of_isUnit_mem _ hT
      rw [show t - 1 = (t * z + t - 1) * (1 - z) - (z - t * z ^ 2) by ring]
      exact I.sub_mem (I.mul_mem_left (t * z + t - 1) hB) hA
    · exact span_eq_top_reflected t z hT

end WP.Geometry.GlobalConormal
