import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.NormalizedFrickePair
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalAxialFrame

/-! Normalize a pair of actual projective holonomies by continuously
adjusting the original oriented axial frame. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.Geometry.HyperbolicModel.Axial

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

private theorem continuous_axial_diagonal : Continuous (D : ℝ → SL(2, ℝ)) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · change Continuous (fun L : ℝ => Real.exp (L / 2))
    exact Real.continuous_exp.comp (continuous_id.div_const (2 : ℝ))
  · change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  · change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  · change Continuous (fun L : ℝ => (Real.exp (L / 2))⁻¹)
    exact (Real.continuous_exp.comp (continuous_id.div_const (2 : ℝ))).inv₀
      (fun L => Real.exp_ne_zero (L / 2))

private theorem axial_diagonal_commute (L M : ℝ) : Commute (D L) (D M) := by
  apply Subtype.ext
  change (D L).val * (D M).val = (D M).val * (D L).val
  simp only [WP.Geometry.HyperbolicModel.Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
    Matrix.SpecialLinearGroup.diag2n, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The unit upper entry normalization is attained locally by a continuous
adjustment of the actual axial frame. Both normalized projective values
are the original holonomies in this same frame. -/
theorem normalize_actual_fricke_pair_locally {X : Type*} [TopologicalSpace X] (s₀ : X)
    (A B : X → PSL2) (C V : X → SL(2, ℝ))
    (hC : ContinuousAt C s₀) (hV : ContinuousAt V s₀)
    (hAx : ∀ᶠ s in 𝓝 s₀, ∃ L : ℝ, 0 < L ∧
      A s = (C s : PSL2) * (D L : PSL2) * (C s : PSL2)⁻¹)
    (hB : ∀ᶠ s in 𝓝 s₀, (V s : PSL2) = B s)
    (hNonzero : ((C s₀)⁻¹ * V s₀ * C s₀) 0 1 ≠ 0) :
    ∃ F : X → SL(2, ℝ), ContinuousAt F s₀ ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ (L : ℝ) (M : SL(2, ℝ)), 0 < L ∧ |M 0 1| = 1 ∧
        A s = (F s : PSL2) * (D L : PSL2) * (F s : PSL2)⁻¹ ∧
        B s = (F s : PSL2) * (M : PSL2) * (F s : PSL2)⁻¹ := by
  let Z (s : X) := (C s)⁻¹ * V s * C s
  have hZ : ContinuousAt Z s₀ := (hC.inv.mul hV).mul hC
  have hUpper : ContinuousAt (fun s => Z s 0 1) s₀ := by
    have h : Continuous (fun Q : SL(2, ℝ) => Q 0 1) := by fun_prop
    exact h.continuousAt.comp' hZ
  let v (s : X) := Real.log |Z s 0 1|
  have hv : ContinuousAt v s₀ := by
    have hLog : ContinuousAt Real.log |Z s₀ 0 1| := Real.continuousAt_log (abs_ne_zero.mpr hNonzero)
    exact hLog.comp' (f := fun s => |Z s 0 1|) hUpper.abs
  let F (s : X) := C s * D (v s)
  have hF : ContinuousAt F s₀ := hC.mul (continuous_axial_diagonal.continuousAt.comp' hv)
  refine ⟨F,hF,?_⟩
  filter_upwards [hAx,hB,hUpper.eventually_ne hNonzero] with s ha hb hs
  obtain ⟨L,hL,hA⟩ := ha
  let M := (D (v s))⁻¹ * Z s * D (v s)
  have hM : |M 0 1| = 1 := by
    change |((D (v s))⁻¹ * Z s * D (v s)) 0 1| = 1
    rw [axial_diagonal_frame_upper_entry,abs_mul,abs_of_pos (Real.exp_pos _)]
    dsimp only [v]
    rw [Real.exp_neg,Real.exp_log (abs_pos.mpr hs),inv_mul_cancel₀ (abs_ne_zero.mpr hs)]
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hF₁ : F s * D L * (F s)⁻¹ = C s * D L * (C s)⁻¹ := by
    calc
      F s * D L * (F s)⁻¹ = C s * (D (v s) * D L * (D (v s))⁻¹) * (C s)⁻¹ := by
        dsimp only [F]
        group
      _ = _ := by rw [(axial_diagonal_commute (v s) L).eq, mul_assoc (D L),
        mul_inv_cancel,mul_one]
  have hF₂ : F s * M * (F s)⁻¹ = V s := by dsimp [F,M,Z]; group
  refine ⟨L,M,hL,hM,?_,?_⟩
  · change A s = q (F s) * q (D L) * (q (F s))⁻¹
    rw [← map_inv,← map_mul,← map_mul,hF₁,map_mul,map_mul,map_inv]
    exact hA
  · change B s = q (F s) * q M * (q (F s))⁻¹
    rw [← map_inv,← map_mul,← map_mul,hF₂]
    exact hb.symm

end WP.V5.Local.BorderedSource
