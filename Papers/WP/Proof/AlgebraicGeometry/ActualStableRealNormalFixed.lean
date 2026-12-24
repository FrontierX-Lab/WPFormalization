import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPeripheralNeighbor

/-! The left limiting endpoint is an actual fixed point of the normalized word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

theorem fixed_tip {A P : SL(2, ℝ)} {x : ℝ} (h : neighbors A x) (hp : aligned P)
    (he : leftTip A = Real.log (P 0 1 / P 1 1)) : (P⁻¹ * A * P) 0 1 = 0 := by
  have hc := h.signs.2.2.1
  have h₀ := (tip_at h.signs h.left).1
  rw [ldiff, he, Real.exp_log (div_pos_of_neg_of_neg hp.2.1 hp.2.2.2),
    sub_eq_iff_eq_add, add_comm (rate A), ← sub_eq_iff_eq_add, ← mul_div_assoc,
    eq_div_iff hp.2.2.2.ne] at h₀
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have h₁ : (A 0 0 - rate A) * (A 1 1 - rate A) = A 1 0 * A 0 1 := by
    have hl := h.left_spec.2
    unfold tau at hl
    linear_combination hd - rate A * hl - mul_inv_cancel₀ (rate_pos A).ne'
  have h₂ : (A 1 1 - rate A) * P 0 1 = A 0 1 * P 1 1 := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination P 1 1 * h₁ - (A 1 1 - rate A) * h₀
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
  linear_combination P 0 1 * h₀ - P 1 1 * h₂

theorem endpoint_fixed [DiscreteTopology G] (hb : LocallyGeodesicBoundary U)
    {j : BoundaryWall U}
    {y : ℝ} (hy : period o ho j G y)
    {P M : SL(2, ℝ)} (hl : same (link o ho i j) P) {g : G}
    (hm : same (matrix o ho i g) M)
    (h : (P⁻¹ * M * P) 0 1 = 0 ∨ (P⁻¹ * M * P) 1 0 = 0) :
    move hG g j = j := by
  let G' := conjugatedGroup G (wallFrame U o ho j)
  let _ : DiscreteTopology G' := conjugatedGroup_discrete _ _
  have hd : diagonal y ∈ G' ∨ -diagonal y ∈ G' := by
    obtain ⟨u, _, hu⟩ := shift_fix hG o ho j hy 1
    rw [Int.cast_one, one_mul] at hu
    rcases hu with e|e
    · exact Or.inl (e ▸ matrix_in o ho j u)
    exact Or.inr (e ▸ matrix_in o ho j u)
  let N := matrix o ho j g
  have he : same N (P⁻¹ * M * P) := by
    have hv := hl.inv
    rw [link_inv] at hv
    have H := frame_link o ho j hv g
    rw [inv_inv] at H
    have hP : same P P := Or.inl rfl
    exact H.trans ((hP.inv.mul hm).mul hP)
  have hf : N 0 1 = 0 ∨ N 1 0 = 0 := by
    rcases he with e|e
    · rwa [e]
    rw [e]
    simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero] using h
  have hh := offDiagonal_zero_iff_of_signed_diagonal_mem G' _ hy.1.ne' hd N
    (Or.inl (matrix_in o ho j g))
  obtain ⟨h₁, h₂⟩ : N 0 1 = 0 ∧ N 1 0 = 0 :=
    hf.elim (fun e => ⟨e, hh.mp e⟩) (fun e => ⟨hh.mpr e, e⟩)
  let z := wallFrame U o ho j • axis 0
  have h₀ : (g : SL(2, ℝ)) • z ∈ j.val := by
    have ha := WP.Geometry.HyperbolicBoundary.smul_axis_of_offDiagonal_zero N h₁ h₂ 0
    unfold N matrix at ha
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at ha
    exact ha.symm ▸ start_mem o ho j _
  by_contra hn
  exact Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn)
    ⟨_, start_mem o ho j 0, rfl⟩ h₀

end WP.Geometry.HyperbolicGaps.Normal
