import Papers.WP.Proof.Local.FlowOverlapUpper

/-! The triangular chart contains a neighborhood of the identity. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open scoped Pointwise

attribute [local instance] frameHaar frameRightHaar

@[fun_prop] theorem continuous_motion : Continuous motion := by
  apply QuotientGroup.continuous_mk.comp (f := WP.Geometry.HyperbolicModel.Axial.diagonal)
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  have hE : Continuous (fun t : ℝ => Real.exp (t/2)) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  have hI : Continuous (fun t : ℝ => (Real.exp (t/2))⁻¹) :=
    hE.inv₀ fun _ => Real.exp_ne_zero _
  change Continuous (fun t : ℝ => (diagonal t).val i j)
  simp_rw [diagonal_val]
  fin_cases i <;> fin_cases j
  · exact hE
  · exact continuous_const
  · exact continuous_const
  · exact hI

def brick (R : ℝ) : Set PSL2 :=
  up '' Icc (-R) R * (motion '' Icc (-R) R) * (dn '' Icc (-R) R)

theorem compact_brick (R : ℝ) : IsCompact (brick R) :=
  ((isCompact_Icc.image continuous_up).mul
    (isCompact_Icc.image continuous_motion)).mul (isCompact_Icc.image continuous_dn)

theorem turn_up (r : ℝ) : turn * up r = dn (-r) * turn := by
  have h := turn_dn (-r)
  rw [neg_neg] at h
  rw [← mul_one (up r), ← turn_mul_turn, ← mul_assoc (up r), ← h]
  simp only [← mul_assoc, turn_mul_turn, one_mul]

theorem brick_pos : 0 < modelFrameHaar (brick 1) := by
  let e : SL(2, ℝ) → PSL2 := fun a => turn * QuotientGroup.mk a * turn
  have he : IsOpenMap e :=
    (isOpenMap_mul_right turn).comp ((isOpenMap_mul_left turn).comp
      QuotientGroup.isOpenMap_coe)
  have hc (i j : Fin 2) : Continuous (fun a : SL(2, ℝ) => a i j) :=
    (continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i)
  have ha : (1 : SL(2, ℝ)) 0 0 ≠ 0 := by simp
  have h₁ : ContinuousAt (fun a : SL(2, ℝ) => -(a 1 0 / a 0 0)) 1 :=
    ((hc 1 0).continuousAt.div (hc 0 0).continuousAt ha).neg
  have h₂ : ContinuousAt (fun a : SL(2, ℝ) => -(2 * Real.log |a 0 0|)) 1 :=
    (continuousAt_const.mul ((hc 0 0).abs.continuousAt.log (abs_ne_zero.mpr ha))).neg
  have h₃ : ContinuousAt (fun a : SL(2, ℝ) => -(a 0 1 / a 0 0)) 1 :=
    ((hc 0 1).continuousAt.div (hc 0 0).continuousAt ha).neg
  have hb : e ⁻¹' brick 1 ∈ 𝓝 1 := by
    have hmem {f : SL(2, ℝ) → ℝ} (h : ContinuousAt f 1) (hf : f 1 = 0) :
        ∀ᶠ a in 𝓝 1, f a ∈ Icc (-1 : ℝ) 1 :=
      h (Icc_mem_nhds (by rw [hf]; norm_num) (by rw [hf]; norm_num))
    filter_upwards [(hc 0 0).continuousAt.eventually_ne ha,
      hmem h₁ (by simp), hmem h₂ (by simp),
      hmem h₃ (by simp)] with a hn h₁' h₂' h₃'
    change turn * QuotientGroup.mk a * turn ∈ brick 1
    rw [split_at_pivot a hn, ← mul_assoc, ← mul_assoc, turn_dn, mul_assoc _ turn,
      turn_motion, ← mul_assoc, mul_assoc _ turn, turn_up, ← mul_assoc,
      mul_assoc _ turn, turn_mul_turn, mul_one]
    exact mul_mem_mul (mul_mem_mul (mem_image_of_mem _ h₁') (mem_image_of_mem _ h₂'))
      (mem_image_of_mem _ h₃')
  obtain ⟨V, hV, ho, hi⟩ := mem_nhds_iff.mp hb
  exact lt_of_lt_of_le ((he V ho).measure_pos modelFrameHaar
    (Nonempty.image e ⟨1, hi⟩)) (measure_mono (image_subset_iff.mpr hV))

end WP.V5.Local.ConformalWitness.Hopf
