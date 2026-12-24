import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiCylinder
import Mathlib.Topology.Order.IntermediateValue

/-! Use actual physical longitude as the polar angle, so a genuine
normal meridian becomes a straight radial segment in the punctured plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set Function
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private def polarRadiusSwitch (flip : Bool) : ℝ ≃ₜ ℝ :=
  if flip then {
    toFun := Neg.neg, invFun := Neg.neg,
    left_inv := neg_neg, right_inv := neg_neg,
    continuous_toFun := continuous_neg, continuous_invFun := continuous_neg }
  else Homeomorph.refl ℝ

private theorem polarRadiusSwitch_apply (flip : Bool) (r : ℝ) :
    polarRadiusSwitch flip r = if flip then -r else r := by cases flip <;> rfl

private def fermiPhysicalPolarCoordinates (L : ℝ) : ℝ×AddCircle L ≃ₜ ℝ×AddCircle L where
  toFun p := (Real.arsinh p.1, p.2 + (Real.log (Real.cosh (Real.arsinh p.1)) : AddCircle L))
  invFun p := (Real.sinh p.1, p.2 - (Real.log (Real.cosh p.1) : AddCircle L))
  left_inv p := by simp only [Real.sinh_arsinh,add_sub_cancel_right]
  right_inv p := by simp only [Real.arsinh_sinh,sub_add_cancel]
  continuous_toFun := (Real.continuous_arsinh.comp continuous_fst).prodMk
    (continuous_snd.add ((AddCircle.continuous_mk' L).comp
      ((Real.continuous_cosh.comp (Real.continuous_arsinh.comp continuous_fst)).log
        (fun z => (Real.cosh_pos _).ne'))))
  continuous_invFun := (Real.continuous_sinh.comp continuous_fst).prodMk
    (continuous_snd.sub ((AddCircle.continuous_mk' L).comp
      ((Real.continuous_cosh.comp continuous_fst).log (fun z => (Real.cosh_pos _).ne'))))

/-- Polar chart for the true cylindrical quotient. Flip the radial sign
when the old curve lies on the other side of the reference parallel. -/
def original_fermi_polar_chart (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (flip : Bool) :
    OrbitSurface (Subgroup.zpowers γ) ≃ₜ {z : ℂ // z ≠ 0} :=
  let L := translationLength γ
  (((quotientHomeomorph γ hγ).trans (fermiPhysicalPolarCoordinates L)).trans
    ((polarRadiusSwitch flip).prodCongr (Homeomorph.refl (AddCircle L)))).trans
    (cylinderPuncture L (translationLength_pos γ hγ).ne')

private theorem cylinderPuncture_coe (L : ℝ) (hL : L≠0) (r : ℝ) (θ : AddCircle L) :
    (cylinderPuncture L hL (r,θ) : ℂ) = Real.exp r • (AddCircle.homeomorphCircle hL θ : ℂ) := by
  rfl

private theorem scalar_polar_meridian_image (R : ℝ→ℝ) (c : ℂ) (a b : ℝ)
    (hR : R '' uIcc a b = uIcc (R a) (R b)) :
    (fun r => R r • c) '' uIcc a b = segment ℝ (R a • c) (R b • c) := by
  let A : ℝ →ᵃ[ℝ] ℂ := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c).toAffineMap
  change (A ∘ R) '' uIcc a b = segment ℝ (A (R a)) (A (R b))
  rw [Set.image_comp,hR,←segment_eq_uIcc,image_segment]

/-- Unlike the uncorrected quotient polar angle, the angle of this
punctured-plane point is independent of its literal Fermi radius. -/
theorem original_fermi_polar_chart_point (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|)
    (flip : Bool) (r s : ℝ) :
    let L := translationLength γ
    let point := conjugator γ hγ • fermiPoint r s
    (original_fermi_polar_chart γ hγ flip (OrbitSurface.projection (Subgroup.zpowers γ) point) : ℂ) =
      Real.exp (if flip then -r else r) •
        (AddCircle.homeomorphCircle (translationLength_pos γ hγ).ne' (s : AddCircle L) : ℂ) := by
  let L := translationLength γ
  have hEll : L>0 := translationLength_pos γ hγ
  have hMul : L*(s/L)=s := mul_div_cancel₀ s hEll.ne'
  have hCoords := cyclic_coordinates_conjugated_fermi γ hγ L r (s/L)
  rw [hMul] at hCoords
  have hQ : quotientHomeomorph γ hγ
      (OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s)) =
      (Real.sinh r, (s : AddCircle L) - (Real.log (Real.cosh r) : AddCircle L)) := by
    rw [quotientHomeomorph_projection]
    (simp only [hCoords, AddCircle.coe_sub]; rfl)
  simp only [original_fermi_polar_chart,Homeomorph.trans_apply,hQ]
  have hF : fermiPhysicalPolarCoordinates L
      (Real.sinh r,(s : AddCircle L)-(Real.log (Real.cosh r) : AddCircle L)) = (r,(s : AddCircle L)) := by
    change (Real.arsinh (Real.sinh r),(s : AddCircle L)-_ +
      (Real.log (Real.cosh (Real.arsinh (Real.sinh r))) : AddCircle L)) = (r,(s : AddCircle L))
    simp only [Real.arsinh_sinh,sub_add_cancel]
  rw [hF]
  change (cylinderPuncture L (translationLength_pos γ hγ).ne'
    (polarRadiusSwitch flip r,(s : AddCircle L)) : ℂ) = _
  rw [cylinderPuncture_coe,polarRadiusSwitch_apply]

/-- The entire literal closed interval at a fixed physical angle maps
onto the ordinary Euclidean segment between its two original endpoints. -/
theorem original_fermi_polar_meridian_segment (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|)
    (flip : Bool) (s a b : ℝ) :
    let e (r : ℝ) : ℂ := original_fermi_polar_chart γ hγ flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s))
    e '' uIcc a b = segment ℝ (e a) (e b) := by
  let L := translationLength γ
  let c : ℂ := AddCircle.homeomorphCircle (translationLength_pos γ hγ).ne' (s : AddCircle L)
  let R (r : ℝ) := Real.exp (if flip then -r else r)
  have hE (r : ℝ) : (original_fermi_polar_chart γ hγ flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s)) : ℂ) = R r • c :=
    original_fermi_polar_chart_point γ hγ flip r s
  have hR : R '' uIcc a b = uIcc (R a) (R b) := by
    cases flip
    · exact Real.continuous_exp.continuousOn.image_uIcc_of_monotoneOn (Real.exp_strictMono.monotone.monotoneOn _)
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn.image_uIcc_of_antitoneOn
        ((Real.exp_strictMono.monotone.comp_antitone (fun _ _ h => neg_le_neg h)).antitoneOn _)
  dsimp only
  have hFun : (fun r : ℝ => (original_fermi_polar_chart γ hγ flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s)) : ℂ)) =
      (fun r => R r • c) :=
    funext hE
  rw [hFun,hE a,hE b]
  exact scalar_polar_meridian_image R c a b hR

/-- The corresponding polar chart of the actual parabolic quotient. Its
angle is the actual horizontal coordinate modulo the original signed period. -/
def original_cusp_polar_chart (γ P : SL(2,ℝ)) (L : ℝ) (hL : L≠0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) :
    OrbitSurface (Subgroup.zpowers γ) ≃ₜ {z : ℂ // z ≠ 0} :=
  (((parabolicQuotientHomeomorph P γ L hForm).trans (Homeomorph.prodComm (AddCircle L) ℝ)).trans
    ((polarRadiusSwitch flip).prodCongr (Homeomorph.refl (AddCircle L)))).trans (cylinderPuncture L hL)

theorem original_cusp_polar_chart_point (γ P : SL(2,ℝ)) (L : ℝ) (hL : L≠0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) (ell r s : ℝ) :
    (original_cusp_polar_chart γ P L hL hForm flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (P • ambientCuspUpper ell (r,s))) : ℂ) =
      Real.exp (if flip then -(ell-r) else ell-r) • (AddCircle.homeomorphCircle hL (s : AddCircle L) : ℂ) := by
  have hQ : parabolicQuotientHomeomorph P γ L hForm
      (OrbitSurface.projection (Subgroup.zpowers γ) (P • ambientCuspUpper ell (r,s))) =
      ((s : AddCircle L),ell-r) := by
    change (((cuspCoordinates P (P • ambientCuspUpper ell (r,s))).1 : AddCircle L),
      (cuspCoordinates P (P • ambientCuspUpper ell (r,s))).2) = _
    simp [cuspCoordinates,horizontalCoordinates,Real.log_exp]
  simp only [original_cusp_polar_chart,Homeomorph.trans_apply,hQ]
  change (cylinderPuncture L hL (polarRadiusSwitch flip (ell-r),(s : AddCircle L)) : ℂ) = _
  rw [cylinderPuncture_coe,polarRadiusSwitch_apply]

theorem original_cusp_polar_meridian_segment (γ P : SL(2,ℝ)) (L : ℝ) (hL : L≠0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (ell s a b : ℝ) :
    let e (r : ℝ) : ℂ := original_cusp_polar_chart γ P L hL hForm flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (P • ambientCuspUpper ell (r,s)))
    e '' uIcc a b = segment ℝ (e a) (e b) := by
  let c : ℂ := AddCircle.homeomorphCircle hL (s : AddCircle L)
  let R (r : ℝ) := Real.exp (if flip then -(ell-r) else ell-r)
  let z (r : ℝ) := OrbitSurface.projection (Subgroup.zpowers γ) (P • ambientCuspUpper ell (r,s))
  have hE (r : ℝ) : (original_cusp_polar_chart γ P L hL hForm flip (z r) : ℂ) = R r • c :=
    original_cusp_polar_chart_point γ P L hL hForm flip ell r s
  have hC : Continuous (fun r : ℝ => ell-r) := continuous_const.sub continuous_id
  have hAnti : Antitone (fun r : ℝ => ell-r) := fun _ _ h => sub_le_sub_left h ell
  have hR : R '' uIcc a b = uIcc (R a) (R b) := by
    cases flip
    · exact (Real.continuous_exp.comp hC).continuousOn.image_uIcc_of_antitoneOn
        ((Real.exp_strictMono.monotone.comp_antitone hAnti).antitoneOn _)
    · exact (Real.continuous_exp.comp hC.neg).continuousOn.image_uIcc_of_monotoneOn
        ((Real.exp_strictMono.monotone.comp (fun _ _ h => neg_le_neg (hAnti h))).monotoneOn _)
  dsimp only
  change (fun r => (original_cusp_polar_chart γ P L hL hForm flip (z r) : ℂ)) '' uIcc a b = _
  rw [show (fun r => (original_cusp_polar_chart γ P L hL hForm flip (z r) : ℂ)) =
    (fun r => R r • c) from funext hE,hE a,hE b]
  exact scalar_polar_meridian_image R c a b hR

/-- The physical radius is ordered by the actual polar norm. -/
theorem original_fermi_polar_chart_norm (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|)
    (flip : Bool) (r s : ℝ) :
    ‖(original_fermi_polar_chart γ hγ flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s)) : ℂ)‖ =
      Real.exp (if flip then -r else r) := by
  rw [original_fermi_polar_chart_point,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Circle.norm_coe,mul_one]

/-- A continuous original curve missing the physical reference parallel
lies outside that parallel's circle for one choice of polar orientation. -/
theorem exists_polar_orientation_outer_original_trace
    (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (q : ℝ→ℍ) (hq : Continuous q) (r₀ : ℝ) :
    let frame := conjugator γ hγ
    let π := OrbitSurface.projection (Subgroup.zpowers γ)
    (∀ t, (fermiCoordinates (frame⁻¹ • q t)).1≠r₀) → ∃ flip : Bool, ∀ t,
      ‖(original_fermi_polar_chart γ hγ flip (π (frame • fermiPoint r₀ 0)) : ℂ)‖ <
        ‖(original_fermi_polar_chart γ hγ flip (π (q t)) : ℂ)‖ := by
  let frame := conjugator γ hγ
  let π := OrbitSurface.projection (Subgroup.zpowers γ)
  let p (t : ℝ) := fermiCoordinates (frame⁻¹ • q t)
  let u := Prod.fst ∘ p
  change (∀ t, u t ≠ r₀) → _
  intro hNo
  have hu : Continuous u := continuous_fst.comp
    (fermiChart.continuous.comp ((continuous_const_smul frame⁻¹).comp hq))
  have hClear : range u⊆Iio r₀ ∪ Ioi r₀ := by
    rintro _ ⟨t,rfl⟩
    exact lt_or_gt_of_ne (hNo t)
  have hDisj : Disjoint (Iio r₀) (Ioi r₀) :=
    disjoint_left.mpr (fun x (hx : x < r₀) (hy : r₀ < x) => lt_irrefl _ (hx.trans hy))
  have hRep (t : ℝ) : frame • fermiPoint (p t).1 (p t).2 = q t := by
    dsimp only [p]
    rw [fermiPoint_coordinates,smul_inv_smul]
  rcases (isPreconnected_range hu).subset_or_subset isOpen_Iio isOpen_Ioi hDisj hClear with h|h
  · refine ⟨true,fun t => ?_⟩
    rw [←hRep t,original_fermi_polar_chart_norm,original_fermi_polar_chart_norm]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (h (mem_range_self t)))
  · refine ⟨false,fun t => ?_⟩
    rw [←hRep t,original_fermi_polar_chart_norm,original_fermi_polar_chart_norm]
    exact Real.exp_lt_exp.mpr (h (mem_range_self t))


end WP.Spectral.RelativeGeodesic
