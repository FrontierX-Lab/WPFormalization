import Papers.WP.Proof.Local.OriginalPairRotate

/-! Exact seam labels and time displacement for the original physical signed visits. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

theorem signedValue_ends (N : ℕ) (t : FiniteTree) :
    signedValue N t 0 = 0 ∧ signedValue N t 1 = 0 := by
  obtain ⟨h0,h1⟩ := contourEdgeVisits_head_last (decode t.1 t.2)
  change (finiteContourEdgeVisits t).head? = _ at h0
  change (finiteContourEdgeVisits t).getLast? = _ at h1
  have hd := signedClock_length_pos t
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hd] at h0
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h1
  have hi : (signedIndex t 0).val = 0 := by
    simp [signedIndex,originalSignedLabelVisitIndex]
  have hj : (signedIndex t 1).val = (finiteContourEdgeVisits t).length - 1 := by
    simp [signedIndex,originalSignedLabelVisitIndex]
  constructor
  · rw [signedValue,signedValue_label,List.get_eq_getElem]
    simp only [hi,Option.some.inj h0]
    exact mul_zero _
  · rw [signedValue,signedValue_label,List.get_eq_getElem]
    simp only [hj,Option.some.inj h1]
    exact mul_zero _

theorem signedStart_near (t : FiniteTree) (s : I) :
    dist (contourGridPhase (signedIndex t s)) s ≤ (t.1.numLeaves : ℝ)⁻¹ := by
  let D := (finiteContourEdgeVisits t).length
  have hp : 0 < (D : ℝ) := Nat.cast_pos.mpr (signedClock_length_pos t)
  have hL : (t.1.numLeaves : ℝ) ≤ (D : ℝ) := by
    apply Nat.cast_le.mpr
    dsimp [D]
    rw [finiteContourEdgeVisits_length]
    have := t.1.numLeaves_pos
    omega
  have ht := t.1.numLeaves_pos
  refine le_trans (b := 1 / (D : ℝ)) ?_ (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr ht) hL)
  let y := (D : ℝ) * (1 - (s:ℝ))
  have hy : 0 ≤ y := mul_nonneg hp.le (sub_nonneg.mpr s.property.2)
  have he : ⌈y⌉₊ ≤ D := Nat.ceil_le.mpr
    (mul_le_of_le_one_right hp.le (sub_le_self _ s.property.1))
  have hu := Nat.ceil_lt_add_one hy
  have hl := Nat.le_ceil y
  have hD : 1 ≤ D := signedClock_length_pos t
  change |((min (D - ⌈y⌉₊) (D - 1) : ℕ) : ℝ) / D - (s : ℝ)| ≤ _
  rw [Nat.cast_min,Nat.cast_sub hD,Nat.cast_one,Nat.cast_sub he,
    div_sub' hp.ne',abs_div,abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  dsimp [y] at hu hl hy
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_min_iff]
    dsimp [y]
    constructor <;> linarith
  · have hi := min_le_left ((D : ℝ) - ⌈y⌉₊) ((D : ℝ) - 1)
    dsimp [y] at hi ⊢
    linarith

end WP.V5.Brownian.BC.SelectedChildJoint
