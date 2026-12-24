import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningTraceData
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! Oppositely oriented parallel originals use the same actual physical
Fermi frame and their literal real parameters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- Read the written original lift in one given primitive Fermi frame
with either sign of its actual deck. The chart works for the whole curve
and its original signed period, without reparametrizing it. -/
theorem exists_original_signed_fermi_lift_coordinates
    (γ δ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (hOrientation : δ=γ ∨ δ=γ⁻¹)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hEnd : q 1=δ • q 0) :
    let P := conjugator γ hγ
    let ℓ := translationLength γ
    ∃ c : LiftedCurve, (c.displacement=1 ∨ c.displacement= -1) ∧
      (∀ t, q t=P • fermiPoint (c.radial t) (ℓ*c.longitudinal t)) ∧
      ∀ r s, δ • (P • fermiPoint r (ℓ*s)) = P • fermiPoint r (ℓ*(s+c.displacement)) := by
  let P := conjugator γ hγ
  let ℓ := translationLength γ
  let e := originalFermiSecantChart P
  let ρ (t : ℝ) := (e (q t)).im
  let θ (t : ℝ) := (e (q t)).re / ℓ
  have hℓ : ℓ ≠ 0 := (translationLength_pos γ hγ).ne'
  have hSmooth : ContDiff ℝ ∞ (fun t => e (q t)) := originalFermiSecantChart_contDiff_curve P q hq
  have hR : ContDiff ℝ 1 ρ := (Complex.imCLM.contDiff.comp hSmooth).of_le (by simp)
  have hT : ContDiff ℝ 1 θ := ((Complex.reCLM.contDiff.comp hSmooth).div_const ℓ).of_le (by simp)
  have hAngle (t : ℝ) : ℓ*θ t=(e (q t)).re := by
    dsimp [θ]
    rw [mul_comm,div_mul_cancel₀ _ hℓ]
  have hModel (t : ℝ) : q t=P • fermiPoint (ρ t) (ℓ*θ t) := by
    apply e.injective
    rw [originalFermiSecantChart_point,hAngle]
  have hForward (r s : ℝ) : γ • (P • fermiPoint r (ℓ*s)) = P • fermiPoint r (ℓ*(s+1)) := by
    calc
      γ • (P • fermiPoint r (ℓ * s)) = P • (diagonal (traceLength γ) • fermiPoint r (ℓ * s)) :=
        Axial.Deformation.action_via_conjugator γ hγ _
      _ = P • fermiPoint r (ℓ * (s + 1)) := by
        rw [← translationLength_eq_traceLength γ hγ, diagonal_smul, ← fermiPoint_shift,
          mul_add, mul_one]
  have hShift : ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ r s, δ • (P • fermiPoint r (ℓ*s)) = P • fermiPoint r (ℓ*(s+σ)) := by
    rcases hOrientation with h | h
    · refine ⟨1,Or.inl rfl,?_⟩
      intro r s
      rw [h]
      exact hForward r s
    · refine ⟨-1,Or.inr rfl,?_⟩
      intro r s
      have he := congrArg (fun p : ℍ => γ⁻¹ • p) (hForward r (s-1))
      rw [inv_smul_smul,sub_add_cancel] at he
      simpa only [h,sub_eq_add_neg] using he.symm
  obtain ⟨σ,hσ,hShift⟩ := hShift
  have hTop := congrArg e (hEnd.trans ((congrArg (fun z : ℍ => δ • z) (hModel 0)).trans (hShift _ _)))
  rw [originalFermiSecantChart_point] at hTop
  have hRadial : ρ 0=ρ 1 := (congrArg Complex.im hTop).symm
  have hLong : θ 1 = θ 0 + σ := by
    apply mul_left_cancel₀ hℓ
    rw [hAngle]
    exact congrArg Complex.re hTop
  let c : LiftedCurve := ⟨ρ,θ,hR,hT,hRadial⟩
  have hDisp : c.displacement=σ := by
    change θ 1-θ 0=σ
    rw [hLong,add_sub_cancel_left]
  refine ⟨c,?_,hModel,?_⟩
  · rw [hDisp]
    exact hσ
  · intro r s
    rw [hDisp]
    exact hShift r s

end WP.Spectral.RelativeGeodesic

noncomputable section
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
namespace WP.Spectral.RelativeGeodesic

private theorem smooth_framedLift (P : SL(2, ℝ)) (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    ContDiff ℝ 1 (fun t => ((P⁻¹ • q t : ℍ) : ℂ)) :=
  (contDiff_iff_contDiffAt.mpr fun t => contDiffAt_moebius_curve P⁻¹
    (hq.contDiffAt (x := t))).of_le (by simp)

/-- Read the full original peripheral lift in its given SL frame. Its
longitudinal displacement is the actual signed parabolic shift. -/
theorem exists_parabolic_originalLiftedCurve (P γ : SL(2, ℝ)) (shift : ℝ)
    (hForm : inFrame P γ = unipotent shift ∨ inFrame P γ = -unipotent shift)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hSeam : q 1 = γ • q 0) :
    ∃ c : LiftedCurve, c.displacement = shift ∧
      (∀ t, q t = P • logHeightPoint (c.radial t) (c.longitudinal t)) ∧
      (∀ r s, γ • (P • logHeightPoint r s) =
        P • logHeightPoint r (s + c.displacement)) := by
  let p (t : ℝ) : ℍ := P⁻¹ • q t
  have hp : ContDiff ℝ 1 (fun t => (p t : ℂ)) := smooth_framedLift P q hq
  have hRe : ContDiff ℝ 1 (fun t => (p t).re) := Complex.reCLM.contDiff.comp hp
  have hIm : ContDiff ℝ 1 (fun t => (p t).im) := Complex.imCLM.contDiff.comp hp
  let r (t : ℝ) := Real.log (p t).im
  let s (t : ℝ) := (p t).re
  have hMove (z : ℍ) : γ • (P • z) = P • (shift +ᵥ z) := by
    rw [← signed_unipotent_action _ _ hForm]
    simp only [inFrame, mul_smul, smul_inv_smul]
  have hEnd : p 1 = shift +ᵥ p 0 := by
    change P⁻¹ • q 1 = _
    rw [hSeam, show q 0 = P • p 0 from (smul_inv_smul P (q 0)).symm, hMove, inv_smul_smul]
  have hClosed : r 0 = r 1 := by
    change Real.log (p 0).im = Real.log (p 1).im
    rw [hEnd, UpperHalfPlane.vadd_im]
  let c : LiftedCurve := ⟨r, s, hIm.log (fun t => (p t).im_ne_zero), hRe, hClosed⟩
  have hDisp : c.displacement = shift := by
    change (p 1).re - (p 0).re = shift
    rw [hEnd, UpperHalfPlane.vadd_re]
    ring
  refine ⟨c, hDisp, ?_, ?_⟩
  · intro t
    have hCoord : logHeightPoint (c.radial t) (c.longitudinal t) = p t := by
      apply UpperHalfPlane.ext_re_im
      · rfl
      · exact Real.exp_log (p t).im_pos
    rw [hCoord]
    exact (smul_inv_smul P (q t)).symm
  · intro r s
    rw [hDisp, hMove]
    congr 1
    apply UpperHalfPlane.ext_re_im
    · change (shift +ᵥ logHeightPoint r s).re = s + shift
      rw [UpperHalfPlane.vadd_re]
      exact add_comm _ _
    · exact UpperHalfPlane.vadd_im _ _

end WP.Spectral.RelativeGeodesic
