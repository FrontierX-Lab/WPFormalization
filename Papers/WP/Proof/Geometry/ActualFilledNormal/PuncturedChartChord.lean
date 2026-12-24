import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Segments

/-! A two-segment detour in a punctured coordinate disk. Both segments
use the same global C1 endpoint parameterization as the filled length. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.UniformInjectivityPath

private theorem flatSegment_ne_origin_of_same_norm (x y : ℂ) (hx : x ≠ 0)
    (hNorm : ‖x‖ = ‖y‖) (hAnti : y ≠ -x) (t : ℝ) :
    flatSegment x y t ≠ 0 := by
  intro h
  let s := Real.smoothTransition t
  have hs : 0 ≤ s := Real.smoothTransition.nonneg t
  have hs₁ : s ≤ 1 := Real.smoothTransition.le_one t
  have he : (1-s) • x + s • y = 0 := by
    rw [show (1-s) • x + s • y = flatSegment x y t by
      unfold flatSegment s
      rw [sub_smul,smul_sub,one_smul]
      abel]
    exact h
  have hNeg : (1-s) • x = -(s • y) := eq_neg_of_add_eq_zero_left he
  have hN := congrArg (fun v : ℂ => ‖v‖) hNeg
  simp only [norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hs,abs_of_nonneg (sub_nonneg.mpr hs₁),← hNorm] at hN
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hHalf : s = 1/2 := by
    have hh := mul_right_cancel₀ hxpos.ne' hN
    linarith
  rw [hHalf,show (1-(1:ℝ)/2) = 1/2 by norm_num,← smul_add] at he
  have hSum := (smul_eq_zero.mp he).resolve_left (by norm_num)
  exact hAnti (eq_neg_of_add_eq_zero_right hSum)

private theorem norm_flatSegment_le_of_same_norm (x y : ℂ)
    (hNorm : ‖x‖ = ‖y‖) (t : ℝ) : ‖flatSegment x y t‖ ≤ ‖x‖ := by
  let s := Real.smoothTransition t
  have h₀ : 0 ≤ s := Real.smoothTransition.nonneg t
  have h₁ : s ≤ 1 := Real.smoothTransition.le_one t
  have he : flatSegment x y t = (1-s) • x + s • y := by
    unfold flatSegment s
    rw [sub_smul,smul_sub,one_smul]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr h₁),←hNorm]
  exact le_of_eq (by ring)

/-- Same-radius nonzero boundary endpoints admit two flat chords inside
the closed disk and off the center, with total Euclidean length at most
four radii. The path is suitable for exact conformal coefficient bounds. -/
theorem exists_two_flat_chords_avoid_center (x y : ℂ) (hx : x ≠ 0)
    (hNorm : ‖x‖ = ‖y‖) :
    ∃ u : ℂ, ‖u‖ = ‖x‖ ∧
      (∀ t : ℝ, flatSegment x u t ≠ 0 ∧ flatSegment u y t ≠ 0 ∧
        ‖flatSegment x u t‖ ≤ ‖x‖ ∧ ‖flatSegment u y t‖ ≤ ‖x‖) ∧
      ‖u-x‖ + ‖y-u‖ ≤ 4*‖x‖ := by
  have hI : Complex.I * x ≠ x := by
    intro e
    have h : (Complex.I-1)*x = 0 := by rw [sub_mul,one_mul,e,sub_self]
    have hI' : Complex.I ≠ 1 := by
      intro he
      have hm := congrArg Complex.im he
      simp at hm
    exact (sub_ne_zero.mpr hI') ((mul_eq_zero.mp h).resolve_right hx)
  have hN : Complex.I * x ≠ -x := by
    intro e
    have h : (Complex.I+1)*x = 0 := by rw [add_mul,one_mul,e,neg_add_cancel]
    have hI' : Complex.I + 1 ≠ 0 := by
      intro hz
      have hm := congrArg Complex.im hz
      simp at hm
    exact hI' ((mul_eq_zero.mp h).resolve_right hx)
  let u := if y = -(Complex.I*x) then -(Complex.I*x) else Complex.I*x
  have hu : ‖u‖ = ‖x‖ := by
    unfold u
    split <;> simp
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact norm_ne_zero_iff.mpr hx)
  have hua : u ≠ -x := by
    unfold u
    split
    · exact fun h => hI (neg_injective h)
    · exact hN
  have hya : y ≠ -u := by
    unfold u
    split
    · rename_i h
      intro he
      rw [h,neg_neg] at he
      have hh : (2:ℂ)*(Complex.I*x) = 0 := by linear_combination -he
      have hz : Complex.I*x = 0 := (mul_eq_zero.mp hh).resolve_left (by norm_num)
      exact hu0 (by simp [u,h,hz])
    · rename_i h
      exact h
  refine ⟨u,hu,fun t => ⟨flatSegment_ne_origin_of_same_norm x u hx hu.symm hua t,
    flatSegment_ne_origin_of_same_norm u y hu0 (hu.trans hNorm) hya t,
    norm_flatSegment_le_of_same_norm x u hu.symm t,?_⟩,?_⟩
  · exact (norm_flatSegment_le_of_same_norm u y (hu.trans hNorm) t).trans_eq hu
  · have h₁ := norm_sub_le u x
    have h₂ := norm_sub_le y u
    rw [hu] at h₁ h₂
    linarith

end WP.V5.Spectral.ActualFilledNormal
