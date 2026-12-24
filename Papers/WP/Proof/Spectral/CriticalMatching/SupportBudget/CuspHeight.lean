import Papers.WP.Proof.Spectral.CriticalMatching.SupportBudget.BasedDisplacement
import Papers.WP.Proof.Geometry.ParabolicHoroball

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SupportBudget
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- An ACTUAL based displacement lower bound controls the normalized physical
height in EVERY supplied signed parabolic frame, not just a chosen cusp label.
The frame width cancels; raw coordinate heights are not claimed invariant. -/
theorem normalized_cusp_height_of_based_displacement
    (A P : SL(2,ℝ)) (q c M : ℝ) (hq : q≠0) (hc : 0<c)
    (hf : inFrame P A=unipotent q ∨ inFrame P A=-unipotent q)
    (hdisp : c≤dist UpperHalfPlane.I (A • UpperHalfPlane.I))
    (z : ℍ) (hz : dist z UpperHalfPlane.I≤M) :
    Real.log ((P⁻¹ • z).im/|q|)≤M-Real.log (2*Real.sinh (c/2)) := by
  have hden : 0<2*Real.sinh (c/2) := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by linarith))
  have hconj : P⁻¹ • (A • UpperHalfPlane.I)=inFrame P A • (P⁻¹ • UpperHalfPlane.I) := by
    simp only [inFrame,mul_smul,smul_inv_smul]
  have hd := (isometry_smul ℍ P⁻¹).dist_eq UpperHalfPlane.I (A • UpperHalfPlane.I)
  rw [hconj] at hd
  have hI : (P⁻¹ • UpperHalfPlane.I).im≤|q|/(2*Real.sinh (c/2)) := by
    by_contra hn
    have hm : P⁻¹ • UpperHalfPlane.I∈horoball q (c/2) := lt_of_not_ge hn
    have hh := (signed_mem_horoball_iff (inFrame P A) q (c/2) hf (by linarith)
      (P⁻¹ • UpperHalfPlane.I)).mp hm
    rw [hd] at hh
    linarith
  have hy : (P⁻¹ • z).im≤(|q|/(2*Real.sinh (c/2)))*Real.exp M := by
    calc
      _ ≤ (P⁻¹ • UpperHalfPlane.I).im*Real.exp (dist (P⁻¹ • z) (P⁻¹ • UpperHalfPlane.I)) :=
        UpperHalfPlane.im_le_im_mul_exp_dist _ _
      _ = (P⁻¹ • UpperHalfPlane.I).im*Real.exp (dist z UpperHalfPlane.I) := by
        rw [(isometry_smul ℍ P⁻¹).dist_eq]
      _ ≤ (|q|/(2*Real.sinh (c/2)))*Real.exp (dist z UpperHalfPlane.I) :=
        mul_le_mul_of_nonneg_right hI (Real.exp_nonneg _)
      _ ≤ (|q|/(2*Real.sinh (c/2)))*Real.exp M :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (div_pos (abs_pos.mpr hq) hden).le
  have hdiv : (P⁻¹ • z).im/|q|≤Real.exp M/(2*Real.sinh (c/2)) := by
    apply (div_le_iff₀ (abs_pos.mpr hq)).mpr
    calc
      _ ≤ (|q|/(2*Real.sinh (c/2)))*Real.exp M := hy
      _ = (Real.exp M/(2*Real.sinh (c/2)))*|q| := by ring
  calc
    _ ≤ Real.log (Real.exp M/(2*Real.sinh (c/2))) :=
      Real.log_le_log (div_pos (P⁻¹ • z).im_pos (abs_pos.mpr hq)) hdiv
    _ = M-Real.log (2*Real.sinh (c/2)) := by
      rw [Real.log_div (Real.exp_ne_zero _) hden.ne',Real.log_exp]

/-- The literal concrete family has one positive displacement constant and
hence one normalized cusp-height formula for all w≥a and all its actual
nontrivial signed parabolics. No model cusp-count or tail estimate is assumed. -/
theorem uniform_source_normalized_cusp_height (a : ℝ) (ha : 2<a) :
    ∃ c : ℝ,0<c ∧ ∀ w : ℝ,a≤w → ∀ γ : (sourceHom w).range,γ≠1 →
      ∀ (P : SL(2,ℝ)) (q : ℝ),q≠0 →
        (inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) →
        ∀ (z : ℍ) (M : ℝ),dist z UpperHalfPlane.I≤M →
          Real.log ((P⁻¹ • z).im/|q|)≤M-Real.log (2*Real.sinh (c/2)) := by
  obtain ⟨c,hc,hgap⟩ := uniform_source_based_displacement a ha
  refine ⟨c,hc,?_⟩
  intro w hw γ hγ P q hq hf z M hz
  exact normalized_cusp_height_of_based_displacement (γ:SL(2,ℝ)) P q c M hq hc hf
    (hgap w hw γ hγ) z hz

end WP.V5.Stage1.SupportBudget
