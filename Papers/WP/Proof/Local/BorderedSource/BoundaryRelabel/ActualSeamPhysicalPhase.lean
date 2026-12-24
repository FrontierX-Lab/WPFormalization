import Papers.WP.Proof.Geometry.HyperbolicAxisOrientation
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.AxisOverlap
import Papers.WP.Proof.Local.DisjointCarriers.ActualSeamHolonomy

/-! Read the full real sewing phase from an arbitrary actual pair of
opposite half-sides. The readout is an equality of the literal PSL maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Joint WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.ConvexDomain

private theorem positive_diagonal_normalizes (A : SL(2,ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) (ha : 0 < A 0 0) :
    ∃ τ : ℝ, A = diagonal τ := by
  let τ := 2 * Real.log (A 0 0)
  have hHalf : τ/2 = Real.log (A 0 0) := by dsimp only [τ]; ring
  have hdet : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,hb,hc,zero_mul,sub_zero] using A.property
  have hd : A 1 1 = (A 0 0)⁻¹ := by
    apply (mul_left_cancel₀ ha.ne')
    rw [hdet,mul_inv_cancel₀ ha.ne']
  refine ⟨τ,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change A 0 0 = Real.exp (τ/2)
    rw [hHalf,Real.exp_log ha]
  · exact hb
  · exact hc
  · change A 1 1 = (Real.exp (τ/2))⁻¹
    rw [hHalf,Real.exp_log ha,hd]

private theorem diagonal_project_normalizes (A : SL(2,ℝ)) (hb : A 0 1 = 0) (hc : A 1 0 = 0) :
    ∃ τ : ℝ, project A = project (diagonal τ) := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,hb,hc,zero_mul,sub_zero] using A.property
  have ha : A 0 0 ≠ 0 := by
    intro he
    rw [he,zero_mul] at hdet
    exact zero_ne_one hdet
  rcases lt_or_gt_of_ne ha with h | h
  · have hB : (-A) 0 1 = 0 := by
      change -(A 0 1) = 0
      rw [hb,neg_zero]
    have hC : (-A) 1 0 = 0 := by
      change -(A 1 0) = 0
      rw [hc,neg_zero]
    have hP : 0 < (-A) 0 0 := by
      change 0 < -(A 0 0)
      exact neg_pos.mpr h
    obtain ⟨τ,hτ⟩ := positive_diagonal_normalizes (-A) hB hC hP
    exact ⟨τ,(project_neg A).symm.trans (congrArg project hτ)⟩
  · obtain ⟨τ,hτ⟩ := positive_diagonal_normalizes A hb hc h
    exact ⟨τ,congrArg project hτ⟩

/-- If the actual seam carries one interior side to the other exterior
side, its exact real phase in the two original frames is a translated
reversal. Both open side conditions follow for the entire plane. -/
theorem original_opposite_seam_has_exact_real_phase
    (P Q : SL(2,ℝ)) (g : PSL2)
    (hAxis : (fun z : ℍ => g • z) '' range (conjugateAxis P) = range (conjugateAxis Q))
    (hOpposite : ∃ z : ℍ, 0 < (P⁻¹ • z).re ∧ (Q⁻¹ • (g • z)).re < 0) :
    ∃ τ : ℝ,
      g = project (Q * (diagonal τ * quarterTurn) * P⁻¹) ∧
      (∀ t : ℝ, g • conjugateAxis P t = conjugateAxis Q (τ-t)) ∧
      (∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) ∧
      ∀ z : ℍ, (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (g • z)).re := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  let M := Q⁻¹*A*P
  have hM (z : ℍ) : M • (P⁻¹ • z) = Q⁻¹ • (A • z) := by
    simp only [M,mul_smul,smul_inv_smul]
  have hImag (t : ℝ) : M • axis t ∈ range axis := by
    have hP : A • conjugateAxis P t ∈ range (conjugateAxis Q) :=
      hAxis ▸ ⟨conjugateAxis P t,mem_range_self t,rfl⟩
    obtain ⟨s,hs⟩ := hP
    have he : M • axis t = axis s := by
      simpa only [M,conjugateAxis,mul_smul,inv_smul_smul] using
        (congrArg (fun z : ℍ => Q⁻¹ • z) hs).symm
    exact ⟨s,he.symm⟩
  have hD : M 0 0 = 0 ∧ M 1 1 = 0 := by
    rcases diagonal_or_antidiagonal_of_diameter M (diameter_of_axis_range M hImag) with h | h
    · obtain ⟨z,hz₀,hz₁⟩ := hOpposite
      have hp := (WP.V5.Stage1.BoundaryPrimitive.diagonal_positive_re_iff M h.1 h.2 (P⁻¹ • z)).2 hz₀
      rw [hM] at hp
      exact (hz₁.not_gt hp).elim
    · exact h
  let D := M*quarterTurn⁻¹
  have hB : D 0 1 = 0 := by
    change (M.val * quarterTurn⁻¹.val) 0 1 = 0
    rw [quarterTurn_inv_val]
    simp [Matrix.mul_apply,Fin.sum_univ_two,hD.1]
  have hC : D 1 0 = 0 := by
    change (M.val * quarterTurn⁻¹.val) 1 0 = 0
    rw [quarterTurn_inv_val]
    simp [Matrix.mul_apply,Fin.sum_univ_two,hD.2]
  obtain ⟨τ,hτ⟩ := diagonal_project_normalizes D hB hC
  have hNormal : project A = project (Q * (diagonal τ * quarterTurn) * P⁻¹) := by
    have h : A = Q*(D*quarterTurn)*P⁻¹ := by dsimp only [D,M]; group
    calc
      _ = project (Q*(D*quarterTurn)*P⁻¹) := congrArg project h
      _ = _ := by simp only [map_mul,map_inv,hτ]
  refine ⟨τ,hNormal,?_,?_,?_⟩
  · intro t
    change project A • conjugateAxis P t = _
    rw [hNormal]
    change (Q * (diagonal τ * quarterTurn) * P⁻¹) • (P • axis t) = Q • axis (τ-t)
    simp only [mul_smul,inv_smul_smul,quarterTurn_axis,diagonal_axis]
    rw [sub_eq_neg_add]
  · intro z
    change 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (A • z)).re < 0
    obtain ⟨he,hpos⟩ := antidiagonal_re M hD.1 hD.2 (P⁻¹ • z)
    rw [← hM,he,div_lt_iff₀ hpos,zero_mul,neg_lt_zero]
  · intro z
    change (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (A • z)).re
    obtain ⟨he,hpos⟩ := antidiagonal_re M hD.1 hD.2 (P⁻¹ • z)
    rw [← hM,he,lt_div_iff₀ hpos,zero_mul,neg_pos]

#print axioms original_opposite_seam_has_exact_real_phase

end WP.V5.Stage1.DisjointCarriers
