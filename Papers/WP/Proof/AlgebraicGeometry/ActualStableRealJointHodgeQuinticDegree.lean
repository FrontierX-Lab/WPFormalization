import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeparated

/-! The degree-nine Todd integral supplies one of the ten exceptional
genus-five readings. The coefficient is on the original geometric discrepancy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

def NineRemaining : Prop :=
  residual [6,5,5] = 0 ∧
  residual [8,6,2] = 0 ∧
  residual [7,6,2,2] = 0 ∧
  residual [6,5,4,2] = 0 ∧
  residual [5,4,4,4] = 0 ∧
  residual [7,5,2,2,2] = 0 ∧
  residual [5,4,4,3,2] = 0 ∧
  residual [5,4,3,3,3] = 0 ∧
  residual [4,3,3,3,3,3] = 0

private theorem separated_zero (h : Slope.MixedTests 5) (k : ℤ) (d : List ℤ)
    (hm : 2 ≤ k - 1) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ k - 1)
    (ht : ((k - 1) :: d).sum = 3 * (5 : ℤ) - 3 + ((k - 1) :: d).length)
    (hr : ∃ i ∈ d, 3 ≤ i ∧ i + 2 ≤ k - 1) : residual (k :: d) = 0 := by
  simpa [residual, sub_eq_zero] using h (k - 1) d hm hd ht hr

set_option maxHeartbeats 1600000 in
-- Reduce only the rows present in the separated-exponent hypothesis.
theorem degree_reading (h : Slope.MixedTests 5) (a : NineRemaining) :
    57480192 * Cubic.toddDegree =
      21377010623273753011200 / 5768535474201873087383 * residual [6,4,4,2,2] := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,_⟩ := a
  rw [← weighted_degree, ← mixed_weighted]
  simp (disch := norm_num) only [mixedResidual, separated_zero h, a₁, a₂, a₃, a₄, a₅,
    a₆, a₇, a₈, mul_zero, add_zero, zero_add, sub_zero]

theorem recover_degree (h : Slope.MixedTests 5) (a : NineRemaining)
    (hd : Cubic.toddDegree = 0) : residual [6,4,4,2,2] = 0 := by
  have e := (degree_reading h a).symm
  rw [hd, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- The original tail with one genus-five test replaced by the genus-four
geometric degree, retaining both implications. -/
theorem from_five_iff_degree :
    Quartic.FromFive ↔ Cubic.toddDegree = 0 ∧ NineRemaining ∧ Separated := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c,d,e,f,g,i,_,j⟩,s⟩ := from_five_iff.mp h
    exact ⟨Cubic.degree_iff_four_four.mpr (four_four h),⟨a,b,c,d,e,f,g,i,j⟩,s⟩
  rintro ⟨hd,h,s⟩
  have h₉ := recover_degree (s 5 le_rfl) h hd
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact from_five_iff.mpr ⟨⟨a,b,c,d,e,f,g,i,h₉,j⟩,s⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
