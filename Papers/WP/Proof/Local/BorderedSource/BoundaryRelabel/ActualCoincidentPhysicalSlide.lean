import Papers.WP.Proof.Geometry.ActualCarrierInterior.Shift
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Geometry.FrameOrientation

/-! Read the sign of real time between two physical frames of one
actual periodic original wall, retaining the exact ambient PSL maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set hiding diagonal
open Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicCollar
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicThin (commute_diagonal_matrices)

theorem physical_slide_conjugate_frame (Q B : SL(2,ℝ)) (t : ℝ) :
    physicalAxisTranslation (B*Q) t =
      project B * physicalAxisTranslation Q t * (project B)⁻¹ := by
  change project ((B*Q)*diagonal t*(B*Q)⁻¹) = project B*project (Q*diagonal t*Q⁻¹)*(project B)⁻¹
  rw [←map_inv,←map_mul,←map_mul]
  congr 1
  group

theorem physical_slide_inverse_time (Q : SL(2,ℝ)) (t : ℝ) :
    physicalAxisTranslation Q (-t) = (physicalAxisTranslation Q t)⁻¹ := by
  change project (Q*diagonal (-t)*Q⁻¹) = (project (Q*diagonal t*Q⁻¹))⁻¹
  rw [←map_inv,←diagonal_inv]
  congr 1
  group

/-- Two coincident complete frames calibrate all real physical times.
The relative frame is either diagonal or antidiagonal, and the latter
reverses the actual PSL translation on the same whole axis. -/
theorem original_coincident_frames_signed_physical_slide (P Q : SL(2,ℝ))
    (hAxis : range (conjugateAxis P) = range (conjugateAxis Q)) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t, physicalAxisTranslation Q (e*t) = physicalAxisTranslation P t := by
  let M := Q⁻¹ * P
  have hP : Q*M = P := by dsimp only [M]; group
  have hz (t : ℝ) : (M • axis t).re = 0 := by
    obtain ⟨u,hu⟩ := (hAxis ▸ mem_range_self t : conjugateAxis P t ∈ range (conjugateAxis Q))
    have he : M • axis t = axis u := by
      simpa only [M,conjugateAxis,mul_smul,inv_smul_smul] using
        (congrArg (fun z : ℍ => Q⁻¹ • z) hu).symm
    rw [he,axis_re]
  have hpoly (u : ℝ) : M 0 0 * M 1 0 * Real.exp u ^ 2 + M 0 1 * M 1 1 = 0 := by
    have he : M 0 0 * M 1 0 * Real.exp u + M 0 1 * M 1 1 / Real.exp u = 0 := by
      rw [←smul_axis_re_div_im,hz,zero_div]
    have hh := congrArg (fun x : ℝ => x * Real.exp u) he
    simpa only [add_mul,div_mul_cancel₀ _ (Real.exp_ne_zero _),zero_mul,pow_two,mul_assoc] using hh
  have h0 := hpoly 0
  have h2 := hpoly (Real.log 2)
  rw [Real.exp_zero] at h0
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2
  have hac : M 0 0 * M 1 0 = 0 := by nlinarith only [h0,h2]
  have hbd : M 0 1 * M 1 1 = 0 := by nlinarith only [h0,h2]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.property
  have hRel : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ t, M * diagonal t = diagonal (e*t) * M := by
    by_cases hc : M 1 0 = 0
    · have hd : M 1 1 ≠ 0 := by intro h; rw [hc,h] at hdet; norm_num at hdet
      have hb : M 0 1 = 0 := (mul_eq_zero.mp hbd).resolve_right hd
      refine ⟨1,Or.inl rfl,fun t => ?_⟩
      rw [one_mul]
      exact (commute_diagonal_matrices (diagonal t) M (by constructor <;> simp [diagonal_val]) ⟨hb,hc⟩).symm.eq
    · have ha : M 0 0 = 0 := (mul_eq_zero.mp hac).resolve_right hc
      have hb : M 0 1 ≠ 0 := by intro h; rw [ha,h] at hdet; norm_num at hdet
      have hd : M 1 1 = 0 := (mul_eq_zero.mp hbd).resolve_left hb
      refine ⟨-1,Or.inr rfl,fun t => ?_⟩
      rw [neg_one_mul]
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,diagonal_val,ha,hd,neg_div,Real.exp_neg,mul_comm]
  obtain ⟨e,he,hSlide⟩ := hRel
  refine ⟨e,he,fun t => ?_⟩
  change project (Q * diagonal (e*t) * Q⁻¹) = project (P * diagonal t * P⁻¹)
  apply congrArg project
  rw [←hP]
  calc
    _ = Q * (diagonal (e*t) * M) * (Q*M)⁻¹ := by group
    _ = _ := by rw [←hSlide]; group

#print axioms physical_slide_conjugate_frame
#print axioms physical_slide_inverse_time
#print axioms original_coincident_frames_signed_physical_slide

end WP.V5.BoundaryRelabelProposal
