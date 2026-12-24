import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceFrame

/-! The triangular chart for holonomies at a labelled end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal


open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.CoreMarking

theorem axial_trace (B : SL(2, ℝ)) (ht : 0 < Matrix.trace B.val)
    (h : IsAxial (q B)) : Matrix.trace B.val = 2 * Real.cosh (physicalLength (q B) / 2) := by
  have hB := (isAxial_mk_iff B).mp h
  change Matrix.trace B.val = 2 * Real.cosh (translationLength B / 2)
  rw [translationLength_eq_arcosh _ hB, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.cosh_arcosh (by linarith),mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),abs_of_pos ht]

variable {X : Type*} [TopologicalSpace X] {A : X → PSL2} {x : X} {L : X → ℝ}

theorem cusp_frame (ha : ContinuousAt A x) (hl : ContinuousAt L x)
    (hc : IsParabolicPSL (A x)) (hp : PositiveParabolicPSL (A x)) :
    ∃ C : X → PSL2, ContinuousAt C x ∧
      ∀ᶠ z in 𝓝 x, IsAxial (A z) → physicalLength (A z) = L z →
        A z = C z * q (upper (L z) 1) * (C z)⁻¹ := by
  obtain ⟨f,hf,hf'⟩ := exists_continuousAt_parabolic_SL_lift (A x) hc
  let B (z : X) := f (A z)
  have hB : ContinuousAt B x := hf.comp' ha
  have hnear : ∀ᶠ z in 𝓝 x, q (B z) = A z ∧ 0 < Matrix.trace (B z).val :=
    ha.tendsto.eventually hf'
  obtain ⟨he,ht⟩ := hnear.self_of_nhds
  obtain ⟨P,hP⟩ := positiveParabolicPSL_unit_frame (B x) (he.symm ▸ hp)
  let G (z : X) := P⁻¹ * B z * P
  have hG : ContinuousAt G x := (continuousAt_const.mul hB).mul continuousAt_const
  have tr (z : X) : Matrix.trace (G z).val = Matrix.trace (B z).val := by
    simpa only [G,inv_inv] using trace_conjugate (B z) (P⁻¹)
  have hbase : G x = unipotent 1 := by
    rcases hP with h|h
    · exact h
    change G x = -unipotent 1 at h
    have htr := tr x
    rw [h,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg] at htr
    norm_num [unipotent,Matrix.trace_fin_two] at htr ht
    linarith
  have htop : 0 < G x 0 1 := by rw [hbase]; exact zero_lt_one
  have hentry : Continuous (fun M : SL(2, ℝ) => M 0 1) := by fun_prop
  let C (z : X) := q (P * frame (G z) (L z))
  have hC : ContinuousAt C x := QuotientGroup.continuous_mk.continuousAt.comp'
    (continuousAt_const.mul (frame_continuous hG hl htop))
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,(hentry.continuousAt.comp' hG).tendsto.eventually
    (lt_mem_nhds htop)] with z hz hz'
  intro hax hℓ
  have htrace : Matrix.trace (G z).val = 2 * Real.cosh (L z / 2) := by
    rw [tr,← hℓ,← hz.1]
    exact axial_trace _ hz.2 (hz.1.symm ▸ hax)
  have hEq : B z = (P * frame (G z) (L z)) * upper (L z) 1 * (P * frame (G z) (L z))⁻¹ := by
    calc
      _ = P * G z * P⁻¹ := by dsimp only [G]; group
      _ = _ := by nth_rw 1 [conjugates _ _ hz' htrace]; group
  exact hz.1.symm.trans ((congrArg q hEq).trans (by rw [map_mul,map_mul,map_inv]))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
