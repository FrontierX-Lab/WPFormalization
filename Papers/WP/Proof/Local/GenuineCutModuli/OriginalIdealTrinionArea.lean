import Papers.WP.Proof.Geometry.ActualPantsMarkedReflectionDeck
import Papers.WP.Proof.Geometry.ActualEvenCanonicalArea
import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.TrivialComponent
import Papers.WP.Proof.Geometry.SemiIdealArea

/-! The original ideal triangle with vertices −1, 1 and ∞ and the exact
cofinite area of its determinant-one reflection double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel Axial AxisClassification ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.V5.Stage1.PlaneArea

/-- The frames of the actual ideal trinion's three original mirror sides. -/
def idealTrinionFrames : Fin 3 → SL(2, ℝ) :=
  ![unipotent (-1), unipotent 1 * Classification.quarterTurn,
    semicircleFrame 0 1 zero_lt_one * Classification.quarterTurn]

private theorem ideal_trinion_unipotent_inv (a : ℝ) : (unipotent a)⁻¹ = unipotent (-a) := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent a).val = (unipotent (-a)).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two,unipotent]

private theorem ideal_trinion_quarterTurn_inv_re (z : ℍ) :
    (Classification.quarterTurn⁻¹ • z).re ≤ 0 ↔ 0 ≤ z.re := by
  have h₀ : Classification.quarterTurn⁻¹ 0 0 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  have h₁ : Classification.quarterTurn⁻¹ 1 1 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  obtain ⟨he,hp⟩ := antidiagonal_re Classification.quarterTurn⁻¹ h₀ h₁ z
  rw [he,div_le_iff₀ hp,zero_mul,neg_nonpos]

theorem idealTrinionFrames_negative_left (z : ℍ) :
    ((idealTrinionFrames 0)⁻¹ • z).re ≤ 0 ↔ z.re ≤ -1 := by
  change ((unipotent (-1))⁻¹ • z).re ≤ 0 ↔ _
  rw [ideal_trinion_unipotent_inv,unipotent_smul,UpperHalfPlane.vadd_re]
  constructor <;> intro h <;> linarith

theorem idealTrinionFrames_negative_right (z : ℍ) :
    ((idealTrinionFrames 1)⁻¹ • z).re ≤ 0 ↔ 1 ≤ z.re := by
  change ((unipotent 1 * Classification.quarterTurn)⁻¹ • z).re ≤ 0 ↔ _
  rw [mul_inv_rev,mul_smul,ideal_trinion_quarterTurn_inv_re,ideal_trinion_unipotent_inv,
    unipotent_smul,UpperHalfPlane.vadd_re]
  constructor <;> intro h <;> linarith

theorem idealTrinionFrames_negative_round (z : ℍ) :
    ((idealTrinionFrames 2)⁻¹ • z).re ≤ 0 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  change ((semicircleFrame 0 1 zero_lt_one * Classification.quarterTurn)⁻¹ • z).re ≤ 0 ↔ _
  simpa only [sub_zero,one_pow] using semicircleFrame_reversed_closed_negative 0 1 zero_lt_one z

theorem idealTrinionFrames_disjoint : Pairwise fun i j : Fin 3 =>
    Disjoint {z : ℍ | ((idealTrinionFrames i)⁻¹ • z).re ≤ 0}
      {z : ℍ | ((idealTrinionFrames j)⁻¹ • z).re ≤ 0} := by
  have hL (z : ℍ) (h : z.re ≤ -1) (hR : z.re ^ 2 + z.im ^ 2 ≤ 1) : False := by
    have hL : 1 ≤ -z.re := by linarith
    have hh := (sq_le_sq₀ zero_le_one (zero_le_one.trans hL)).mpr hL
    nlinarith only [hh,hR,sq_pos_of_ne_zero z.im_pos.ne']
  have hR (z : ℍ) (h : 1 ≤ z.re) (hC : z.re ^ 2 + z.im ^ 2 ≤ 1) : False := by
    have hh := (sq_le_sq₀ zero_le_one (zero_le_one.trans h)).mpr h
    nlinarith only [hh,hC,sq_pos_of_ne_zero z.im_pos.ne']
  intro i j hij
  apply disjoint_left.mpr
  intro z hi hj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · linarith [(idealTrinionFrames_negative_left z).mp hi,(idealTrinionFrames_negative_right z).mp hj]
  · exact hL z ((idealTrinionFrames_negative_left z).mp hi) ((idealTrinionFrames_negative_round z).mp hj)
  · linarith [(idealTrinionFrames_negative_left z).mp hj,(idealTrinionFrames_negative_right z).mp hi]
  · exact hij rfl
  · exact hR z ((idealTrinionFrames_negative_right z).mp hi) ((idealTrinionFrames_negative_round z).mp hj)
  · exact hL z ((idealTrinionFrames_negative_left z).mp hj) ((idealTrinionFrames_negative_round z).mp hi)
  · exact hR z ((idealTrinionFrames_negative_right z).mp hj) ((idealTrinionFrames_negative_round z).mp hi)
  · exact hij rfl

def idealTrinionPoint : ℍ := ⟨⟨0,2⟩,by norm_num⟩

theorem idealTrinionPoint_positive (i : Fin 3) :
    0 < ((idealTrinionFrames i)⁻¹ • idealTrinionPoint).re := by
  apply lt_of_not_ge
  fin_cases i
  · change ¬ ((idealTrinionFrames 0)⁻¹ • idealTrinionPoint).re ≤ 0
    rw [idealTrinionFrames_negative_left]
    norm_num [idealTrinionPoint]
  · change ¬ ((idealTrinionFrames 1)⁻¹ • idealTrinionPoint).re ≤ 0
    rw [idealTrinionFrames_negative_right]
    norm_num [idealTrinionPoint]
  · change ¬ ((idealTrinionFrames 2)⁻¹ • idealTrinionPoint).re ≤ 0
    rw [idealTrinionFrames_negative_round]
    norm_num [idealTrinionPoint]

/-- The determinant-one reflection deck group of the actual ideal triangle. -/
def idealTrinionDeck : Subgroup SL(2, ℝ) :=
  finiteReflectionChamberEvenGroup idealTrinionFrames idealTrinionPoint idealTrinionPoint_positive

instance idealTrinionDeck_discrete : DiscreteTopology idealTrinionDeck :=
  (finiteReflectionChamberEvenGroup_geometry idealTrinionFrames idealTrinionFrames_disjoint
    idealTrinionPoint idealTrinionPoint_positive).1

instance idealTrinionDeck_free : IsCancelSMul idealTrinionDeck ℍ :=
  (finiteReflectionChamberEvenGroup_geometry idealTrinionFrames idealTrinionFrames_disjoint
    idealTrinionPoint idealTrinionPoint_positive).2.1

private theorem idealTrinion_mem_chamber_interior (z : ℍ) :
    z ∈ interior (finiteReflectionChamber idealTrinionFrames) ↔
      -1 < z.re ∧ z.re < 1 ∧ 1 < z.re ^ 2 + z.im ^ 2 := by
  have h (i : Fin 3) : z ∈ interior (finiteReflectionChamber idealTrinionFrames) →
      0 < ((idealTrinionFrames i)⁻¹ • z).re := by
    intro hz
    have hNonneg : 0 ≤ ((idealTrinionFrames i)⁻¹ • z).re := interior_subset hz i
    apply lt_of_le_of_ne hNonneg
    intro he
    have hf : z ∈ frontier (finiteReflectionChamber idealTrinionFrames) := by
      rw [frontier_finiteReflectionChamber idealTrinionFrames idealTrinionFrames_disjoint]
      exact mem_iUnion.mpr ⟨i,(frame_axis_iff _ _).mpr he.symm⟩
    exact (disjoint_left.mp disjoint_interior_frontier) hz hf
  constructor
  · intro hz
    exact ⟨lt_of_not_ge (fun he => (h 0 hz).not_ge ((idealTrinionFrames_negative_left z).mpr he)),
      lt_of_not_ge (fun he => (h 1 hz).not_ge ((idealTrinionFrames_negative_right z).mpr he)),
      lt_of_not_ge (fun he => (h 2 hz).not_ge ((idealTrinionFrames_negative_round z).mpr he))⟩
  · intro hz
    apply mem_interior_finiteReflectionChamber
    intro i
    apply lt_of_not_ge
    fin_cases i
    · exact fun he => hz.1.not_ge ((idealTrinionFrames_negative_left z).mp he)
    · exact fun he => hz.2.1.not_ge ((idealTrinionFrames_negative_right z).mp he)
    · exact fun he => hz.2.2.not_ge ((idealTrinionFrames_negative_round z).mp he)

/-- The exact physical area of the original ideal triangle's reflection
quotient is twice the area of the actual ideal triangle. -/
theorem idealTrinionDeck_area : OrbitSurface.area idealTrinionDeck univ = ENNReal.ofReal (2 * Real.pi) := by
  let C := finiteReflectionChamber idealTrinionFrames
  let T : Subgroup SL(2, ℝ) := ⊥
  let _ : IsCancelSMul T ℍ := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
    intro d _ _
    exact Subtype.ext (Subgroup.mem_bot.mp d.property)
  have hInv : Invariant T C := by
    intro d y hy
    have hd : d = 1 := Subtype.ext (Subgroup.mem_bot.mp d.property)
    simpa [hd] using hy
  have hC := isClosed_finiteReflectionChamber idealTrinionFrames
  have hGeo := locallyGeodesicBoundary_finiteReflectionChamber idealTrinionFrames idealTrinionFrames_disjoint
  let i := finiteReflectionChamberWall idealTrinionFrames idealTrinionFrames_disjoint (0 : Fin 3)
  let p := conjugateAxis (idealTrinionFrames 0) 0
  have hp : p ∈ frontier C := by
    change p ∈ frontier (finiteReflectionChamber idealTrinionFrames)
    rw [frontier_finiteReflectionChamber idealTrinionFrames idealTrinionFrames_disjoint]
    exact mem_iUnion.mpr ⟨0,mem_range_self 0⟩
  let _ : Nonempty (boundary T C) := ⟨boundaryProjection T C hInv hC ⟨p,hp⟩⟩
  have hQ : canonicalArea T C univ = volume C := by
    rw [canonicalArea_univ T C hInv hC]
    exact (trivial_quotient_area_frontier T rfl C hC.measurableSet).1
  have hInt : interior C = {z : ℍ | -1 < z.re ∧ z.re < 1 ∧ 1 < z.re ^ 2 + z.im ^ 2} :=
    ext idealTrinion_mem_chamber_interior
  have hCf : C \ frontier C = interior C := by
    rw [hC.frontier_eq]
    ext z
    exact ⟨fun hz => Classical.byContradiction (fun hn => hz.2 ⟨hz.1,hn⟩),
      fun hz => ⟨interior_subset hz,fun h => h.2 hz⟩⟩
  have hArea : volume C = ENNReal.ofReal Real.pi := by
    rw [← measure_sdiff_null (s := C) (frontier_volume_zero C hGeo),hCf,hInt,volume_standardIdealTriangle]
  have hEven := wallMaps_area_univ T C idealTrinionPoint
    (mem_interior_finiteReflectionChamber idealTrinionFrames idealTrinionPoint idealTrinionPoint_positive)
    hInv hC (geodesicallyConvex_finiteReflectionChamber idealTrinionFrames) hGeo i
  rw [hQ,hArea] at hEven
  calc
    _ = 2 * ENNReal.ofReal Real.pi := hEven
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),ENNReal.ofReal_ofNat]

end WP.V5.Local.BorderedSource
