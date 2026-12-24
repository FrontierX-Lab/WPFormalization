import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPatchPair
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjPermutation
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPlaneCoordinates

/-! The actual original nine affine chart frames express the three ordered
projective residues and both complementary logarithmic sections. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry Polynomial
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- The three residues in the original homogeneous chart, before changing the base patch. -/
def localNativeLogarithmicResidueValues (j l : Fin 3) : nativeRing K j :=
  originalLogResidueValues (nativeGroundMap K j (markedParameter K))
    (nativeRatioValues K j 0) (nativeRatioValues K j 1) (nativeRatioValues K j 2)
    l

/-- The ordered residues in the true original homogeneous frame on chart `(i,j)`. -/
def nativeLogarithmicResidueValues (i j l : Fin 3) : nativeRing K j :=
  localNativeLogarithmicResidueValues K j (markedLogCoordinatePermutation i l)

/-- The residue coordinates cover the actual original chart by their principal opens. -/
theorem nativeLogarithmicResidueValues_span (i j : Fin 3) :
    Ideal.span (Set.range (nativeLogarithmicResidueValues K i j)) = ⊤ := by
  let t := nativeGroundMap K j (markedParameter K)
  let x := nativeRatioValues K j 0
  let y := nativeRatioValues K j 1
  let z := nativeRatioValues K j 2
  let r := originalLogResidueValues t x y z
  let I := Ideal.span (Set.range (nativeLogarithmicResidueValues K i j))
  have hr (l : Fin 3) : r l ∈ I := by
    obtain ⟨k, hk⟩ := (markedLogCoordinatePermutation i).surjective l
    exact Ideal.subset_span ⟨k, congrArg r hk⟩
  have ht : IsUnit (t - 1) := by
    have h := (markedParameter_sub_one_unit K).map (nativeGroundMap K j)
    simpa only [map_sub, map_one] using h
  have hz : z ∈ I := by
    apply (Ideal.unit_mul_mem_iff_mem I ht).mp
    rw [show (t - 1) * z = r 2 - r 1 by dsimp [r, originalLogResidueValues]; ring]
    exact I.sub_mem (hr 2) (hr 1)
  have hx : x ∈ I := by
    rw [show x = r 2 + z by dsimp [r, originalLogResidueValues]; ring]
    exact I.add_mem (hr 2) hz
  have hy : y ∈ I := by
    rw [show y = (r 0 - r 2) + t * z by dsimp [r, originalLogResidueValues]; ring]
    exact I.add_mem (I.sub_mem (hr 0) (hr 2)) (I.mul_mem_left t hz)
  apply I.eq_top_iff_one.mpr
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

/-- The original native section coefficient is exactly the indicated fixed-plane
hyperplane form evaluated on the original ordered residues. -/
def originalLogCutCoefficient (i j : Fin 3) (b : Bool) : nativeRing K j :=
  (Scheme.ΓSpecIso (nativeRing K j)).hom
    ((nativeSectionsIso K j).hom (markedLogLinearCoefficient K
      (complementaryLogPatchForms K i b) j))

private theorem swap_residues_one_two_zero : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide

private theorem swap_residues_zero_one_two : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide

attribute [local simp] swap_residues_one_two_zero swap_residues_zero_one_two

/-- The separately specified local section is the actual ordered-plane form. -/
theorem nativeLogarithmicResidueValues_cut (i j : Fin 3) (b : Bool) :
    originalLogCutCoefficient K i j b =
      if b then nativeLogarithmicResidueValues K i j 0 - nativeLogarithmicResidueValues K i j 2
      else -nativeLogarithmicResidueValues K i j 1 := by
  rw [originalLogCutCoefficient, markedLogLinearCoefficient_native, Fin.sum_univ_three]
  fin_cases i <;> cases b <;>
    simp [complementaryLogPatchForms, nativeLogarithmicResidueValues, originalLogResidueValues,
      localNativeLogarithmicResidueValues, markedLogCoordinatePermutation] <;> ring

end WP.Geometry.GlobalConormal
