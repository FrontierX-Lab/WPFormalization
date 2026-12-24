import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCyclicPolar
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCyclicPolarSwitch
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc

/-! The meridians of the actual hyperbolic and parabolic cyclic quotients
cross the original smooth contour on opposite sides at genuine regular contacts. -/

noncomputable section
set_option autoImplicit false
open Function Set Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- The actual Fermi normal meridian switches sides of an original simple
curve in its genuine cyclic Jordan rendering whenever the original
Fermi angular lift is transverse at the selected meridian. -/
theorem actual_fermi_polar_meridian_switches_original_contour
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (flip : Bool) (s : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    let P := conjugator γ hγ
    let L := translationLength γ
    let e := originalFermiSecantChart P
    let pK := OrbitSurface.projection (Subgroup.zpowers γ)
    let render := original_fermi_polar_chart γ hγ flip
    let Φ := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
    let f (t : ℝ) := Φ (render (pK (q t))).val
    let m (r : ℝ) := Φ (render (pK (P • fermiPoint r s))).val
    Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) →
    (∀ (t : ℝ) (n : ℤ), (e (q t)).re = s+(n : ℝ)*L → deriv (fun x => (e (q x)).re) t ≠ 0) →
    MeridianSwitchesOriginalJordan m (range f) := by
  let P := conjugator γ hγ
  let L := translationLength γ
  let e := originalFermiSecantChart P
  let pK := OrbitSurface.projection (Subgroup.zpowers γ)
  let render := original_fermi_polar_chart γ hγ flip
  let Φ := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  let f (t : ℝ) := Φ (render (pK (q t))).val
  let m (r : ℝ) := Φ (render (pK (P • fermiPoint r s))).val
  change Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) → _
  intro hp hSimple hJ hReg
  let rel (r : ℝ) := if flip then -r else r
  let ρ (t : ℝ) := (e (q t)).im
  let θ (t : ℝ) := (e (q t)).re
  have hL : L ≠ 0 := (translationLength_pos γ hγ).ne'
  have hE : ContDiff ℝ ∞ (fun t => e (q t)) := originalFermiSecantChart_contDiff_curve P q hq
  have hρ : ContDiff ℝ ∞ ρ := Complex.imCLM.contDiff.comp hE
  have hθ : ContDiff ℝ ∞ θ := Complex.reCLM.contDiff.comp hE
  have hRel : ContDiff ℝ ∞ rel := by
    cases flip
    · exact (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))
    · exact (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).neg
  have hMono : StrictMono rel ∨ StrictAnti rel := by
    cases flip
    · exact Or.inl strictMono_id
    · exact Or.inr (fun _ _ h => neg_lt_neg h)
  have hQcont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hf : Continuous f := Φ.continuous.comp (continuous_subtype_val.comp
    (render.continuous.comp ((OrbitSurface.continuous_projection _).comp hQcont)))
  have hRep (t : ℝ) : q t = P • fermiPoint (ρ t) (θ t) := by
    apply e.injective
    rw [originalFermiSecantChart_point]
  have hF (t : ℝ) : f t = Φ (Real.exp (rel (ρ t)) • (AddCircle.homeomorphCircle hL (θ t : AddCircle L) : ℂ)) := by
    change Φ (render (pK (q t))).val = _
    rw [hRep t,original_fermi_polar_chart_point]
  have hM (t : ℝ) : m t = Φ (Real.exp (rel t) • (AddCircle.homeomorphCircle hL (s : AddCircle L) : ℂ)) := by
    change Φ (render (pK (P • fermiPoint t s))).val = _
    rw [original_fermi_polar_chart_point]
  exact meridian_switches_of_original_cyclic_polar_expression f m hf hp hSimple hJ L hL s
    (rel ∘ ρ) θ rel (hRel.comp hρ) hθ hRel.continuous hMono hF hM hReg

/-- The genuine horizontal cusp coordinate gives the same transverse
side switch for an original peripheral contour in its parabolic quotient. -/
theorem actual_cusp_polar_meridian_switches_original_contour
    (γ P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (ell s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    let pK := OrbitSurface.projection (Subgroup.zpowers γ)
    let render := original_cusp_polar_chart γ P L hL hForm flip
    let Φ := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
    let f (t : ℝ) := Φ (render (pK (q t))).val
    let m (r : ℝ) := Φ (render (pK (P • ambientCuspUpper ell (r,s)))).val
    let θ (t : ℝ) := (P⁻¹ • q t).re
    Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) →
    (∀ (t : ℝ) (n : ℤ), θ t = s+(n : ℝ)*L → deriv θ t ≠ 0) →
    MeridianSwitchesOriginalJordan m (range f) := by
  let pK := OrbitSurface.projection (Subgroup.zpowers γ)
  let render := original_cusp_polar_chart γ P L hL hForm flip
  let Φ := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  let f (t : ℝ) := Φ (render (pK (q t))).val
  let m (r : ℝ) := Φ (render (pK (P • ambientCuspUpper ell (r,s)))).val
  let w (t : ℝ) := P⁻¹ • q t
  let θ (t : ℝ) := (w t).re
  let ρ (t : ℝ) := ell - Real.log (w t).im
  let rel (r : ℝ) := if flip then -(ell-r) else ell-r
  change Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) → _
  intro hp hSimple hJ hReg
  have hW : ContDiff ℝ ∞ (fun t => (w t : ℂ)) := contDiff_iff_contDiffAt.mpr fun t =>
    contDiffAt_moebius_curve P⁻¹ (hq.contDiffAt (x := t))
  have hθ : ContDiff ℝ ∞ θ := Complex.reCLM.contDiff.comp hW
  have hHeight : ContDiff ℝ ∞ (fun t => Real.log (w t).im) :=
    (Complex.imCLM.contDiff.comp hW).log (fun t => (w t).im_ne_zero)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub hHeight
  have hSub : ContDiff ℝ ∞ (fun r : ℝ => ell-r) := contDiff_const.sub contDiff_id
  have hRel : ContDiff ℝ ∞ rel := by
    cases flip
    · exact hSub
    · exact hSub.neg
  have hAnti : StrictAnti (fun r : ℝ => ell-r) := fun _ _ h => sub_lt_sub_left h ell
  have hMono : StrictMono rel ∨ StrictAnti rel := by
    cases flip
    · exact Or.inr hAnti
    · exact Or.inl (fun _ _ h => neg_lt_neg (hAnti h))
  have hQcont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hf : Continuous f := Φ.continuous.comp (continuous_subtype_val.comp
    (render.continuous.comp ((OrbitSurface.continuous_projection _).comp hQcont)))
  have hRep (t : ℝ) : q t = P • ambientCuspUpper ell (ρ t,θ t) := by
    have hW' : ambientCuspUpper ell (ρ t,θ t) = w t := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · change Real.exp (ell-(ell-Real.log (w t).im)) = (w t).im
        rw [sub_sub_cancel,Real.exp_log (w t).im_pos]
    rw [hW']
    exact (smul_inv_smul P (q t)).symm
  have hF (t : ℝ) : f t = Φ (Real.exp (rel (ρ t)) • (AddCircle.homeomorphCircle hL (θ t : AddCircle L) : ℂ)) := by
    change Φ (render (pK (q t))).val = _
    rw [hRep t,original_cusp_polar_chart_point]
  have hM (t : ℝ) : m t = Φ (Real.exp (rel t) • (AddCircle.homeomorphCircle hL (s : AddCircle L) : ℂ)) := by
    change Φ (render (pK (P • ambientCuspUpper ell (t,s)))).val = _
    rw [original_cusp_polar_chart_point]
  exact meridian_switches_of_original_cyclic_polar_expression f m hf hp hSimple hJ L hL s
    (rel ∘ ρ) θ rel (hRel.comp hρ) hθ hRel.continuous hMono hF hM hReg

/-- The physical vertical cusp ray is the zero-radius longitudinal Fermi
ray in the translated original parabolic frame. -/
theorem original_cusp_meridian_eq_translated_fermi_axis
    (P : SL(2, ℝ)) (ell s r : ℝ) :
    P • ambientCuspUpper ell (r,s) = (P * unipotent s) • fermiPoint 0 (ell-r) := by
  rw [mul_smul,unipotent_smul]
  apply congrArg (fun z : ℍ => P • z)
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change s = s + (fermiPoint 0 (ell-r)).re
    simp [fermiPoint]
  · change (ambientCuspUpper ell (r,s)).im = (s +ᵥ fermiPoint 0 (ell-r)).im
    rw [UpperHalfPlane.vadd_im,ambientCuspUpper_im]
    simp [fermiPoint]


end WP.Spectral.RelativeGeodesic
