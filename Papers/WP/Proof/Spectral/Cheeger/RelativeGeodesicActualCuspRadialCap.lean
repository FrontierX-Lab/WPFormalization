import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspMeridian
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialCap

/-! Use the physical cusp meridian in the punctured-plane cap selection. -/

noncomputable section
set_option autoImplicit false

open Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- The actual point at the unwrapped horizontal location and signed height
of the original cusp chart. -/
def originalCuspChartPoint (P : SL(2, ℝ)) (flip : Bool) (r s : ℝ) : ℍ :=
  (originalCuspSecantChart P flip).symm ⟨s, r⟩

theorem originalCuspChartPoint_eq (P : SL(2, ℝ)) (flip : Bool) (r s : ℝ) :
    originalCuspChartPoint P flip r s =
      P • ambientCuspUpper 0 (if flip then r else -r, s) :=
  originalCuspSecantChart_inverse_point P flip ⟨s, r⟩

@[simp] theorem originalCuspSecantChart_chartPoint (P : SL(2, ℝ)) (flip : Bool) (r s : ℝ) :
    originalCuspSecantChart P flip (originalCuspChartPoint P flip r s) = ⟨s, r⟩ :=
  (originalCuspSecantChart P flip).apply_symm_apply _

/-- Parameterize the same closed actual meridian by the signed height. -/
theorem actual_cusp_chart_meridian_isClosedEmbedding (γ P : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) (s : ℝ) :
    IsClosedEmbedding (fun r : ℝ => OrbitSurface.projection (Subgroup.zpowers γ)
      (originalCuspChartPoint P flip r s)) := by
  have h := actual_cusp_cyclic_meridian_isClosedEmbedding γ P L hForm 0 s
  cases flip
  · have hNeg : IsClosedEmbedding (fun r : ℝ => OrbitSurface.projection (Subgroup.zpowers γ)
        (P • ambientCuspUpper 0 (-r, s))) := h.comp (Homeomorph.neg ℝ).isClosedEmbedding
    simpa only [originalCuspChartPoint_eq, Bool.false_eq_true, ite_false] using hNeg
  · simpa only [originalCuspChartPoint_eq, ite_true] using h

theorem actual_cusp_chart_meridian_mem_iff (γ P : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (s : ℝ) (z : ℍ) :
    OrbitSurface.projection (Subgroup.zpowers γ) z ∈
      range (fun r : ℝ => OrbitSurface.projection (Subgroup.zpowers γ)
        (originalCuspChartPoint P flip r s)) ↔
    ∃ n : ℤ, (originalCuspSecantChart P flip z).re = s + (n : ℝ) * L := by
  rw [← actual_cusp_cyclic_meridian_mem_iff γ P L hForm flip s z]
  cases flip
  · constructor
    · rintro ⟨r, hr⟩
      exact ⟨-r, by simpa only [originalCuspChartPoint_eq, Bool.false_eq_true, ite_false] using hr⟩
    · rintro ⟨r, hr⟩
      exact ⟨-r, by simpa only [originalCuspChartPoint_eq, Bool.false_eq_true, ite_false, neg_neg] using hr⟩
  · simp only [originalCuspChartPoint_eq, ite_true]

/-- Render the original parabolic cyclic quotient in the same punctured
Jordan plane as a Fermi cyclic quotient. -/
def original_cusp_jordan_rendering (γ P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) :
    OrbitSurface (Subgroup.zpowers γ) ≃ₜ {x : Plane // x ≠ 0} :=
  let E := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  (original_cusp_polar_chart γ P L hL hForm flip).trans (E.subtype (fun z : ℂ => by
    change z ≠ 0 ↔ E z ≠ 0
    rw [← WP.Topology.DiskCrosscut.complexPlane_zero]
    exact not_congr E.injective.eq_iff.symm))

private theorem original_cusp_rendered_point (γ P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) (r s : ℝ) :
    (original_cusp_jordan_rendering γ P L hL hForm flip
      (OrbitSurface.projection (Subgroup.zpowers γ) (originalCuspChartPoint P flip r s))).val =
      WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
        (Real.exp r • (AddCircle.homeomorphCircle hL (s : AddCircle L) : ℂ)) := by
  rw [originalCuspChartPoint_eq]
  change WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
    ((original_cusp_polar_chart γ P L hL hForm flip (OrbitSurface.projection _
      (P • ambientCuspUpper 0 (if flip then r else -r, s)))) : ℂ) = _
  rw [original_cusp_polar_chart_point]
  cases flip <;> simp

/-- In the original rendered cusp both the radial coordinate and the
straight meridian segment agree with the prescribed signed height. -/
theorem original_cusp_rendered_meridian_segment (γ P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) (s : ℝ) :
    let p := OrbitSurface.projection (Subgroup.zpowers γ)
    let e := original_cusp_jordan_rendering γ P L hL hForm flip
    let ray (r : ℝ) := (e (p (originalCuspChartPoint P flip r s))).val
    (∀ r, ‖ray r‖ = Real.exp r) ∧
    (∀ a b : ℝ, a ≤ b → ray '' Icc a b = segment ℝ (ray a) (ray b)) := by
  let p := OrbitSurface.projection (Subgroup.zpowers γ)
  let e := original_cusp_jordan_rendering γ P L hL hForm flip
  let ray (r : ℝ) := (e (p (originalCuspChartPoint P flip r s))).val
  let E := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  let c := AddCircle.homeomorphCircle hL (s : AddCircle L)
  have hPoint (r : ℝ) : ray r = E (Real.exp r • (c : ℂ)) :=
    original_cusp_rendered_point γ P L hL hForm flip r s
  refine ⟨?_, ?_⟩
  · intro r
    change ‖ray r‖ = _
    rw [hPoint, WP.Topology.DiskCrosscut.complexPlane_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Circle.norm_coe, mul_one]
  · intro a b hab
    change ray '' Icc a b = segment ℝ (ray a) (ray b)
    let A : ℝ →ᵃ[ℝ] Plane := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (E c)).toAffineMap
    have he : ray = A ∘ Real.exp := by
      funext r
      rw [hPoint]
      exact Complex.orthonormalBasisOneI.repr.map_smul _ _
    have hInterval : Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by
      rw [← uIcc_of_le hab, ← uIcc_of_le (Real.exp_le_exp.mpr hab)]
      exact Real.continuous_exp.continuousOn.image_uIcc_of_monotoneOn
        (Real.exp_strictMono.monotone.monotoneOn _)
    rw [he, image_comp, hInterval, ← uIcc_of_le (Real.exp_le_exp.mpr hab),
      ← segment_eq_uIcc, image_segment]
    rfl

theorem actual_cusp_rendered_meridian_switch (γ P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    let p := OrbitSurface.projection (Subgroup.zpowers γ)
    let e := original_cusp_jordan_rendering γ P L hL hForm flip
    let f (t : ℝ) := (e (p (q t))).val
    let m (r : ℝ) := (e (p (originalCuspChartPoint P flip r s))).val
    let θ (t : ℝ) := (originalCuspSecantChart P flip (q t)).re
    Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) →
    (∀ (t : ℝ) (n : ℤ), θ t = s + (n : ℝ) * L → deriv θ t ≠ 0) →
    MeridianSwitchesOriginalJordan m (range f) := by
  let p := OrbitSurface.projection (Subgroup.zpowers γ)
  let e := original_cusp_jordan_rendering γ P L hL hForm flip
  let d := originalCuspSecantChart P flip
  let f (t : ℝ) := (e (p (q t))).val
  let m (r : ℝ) := (e (p (originalCuspChartPoint P flip r s))).val
  let θ (t : ℝ) := (d (q t)).re
  let ρ (t : ℝ) := (d (q t)).im
  change Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) → _
  intro hp hSimple hJ hTrans
  have hdf := originalCuspSecantChart_contDiff_curve P flip q hq
  have hQCont := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hf := continuous_subtype_val.comp
    (e.continuous.comp ((OrbitSurface.continuous_projection _).comp hQCont))
  have hF (t : ℝ) : f t = WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
      (Real.exp (ρ t) • (AddCircle.homeomorphCircle hL (θ t : AddCircle L) : ℂ)) := by
    have hPt : originalCuspChartPoint P flip (ρ t) (θ t) = q t := by
      change d.symm ⟨(d (q t)).re, (d (q t)).im⟩ = q t
      rw [show (⟨(d (q t)).re, (d (q t)).im⟩ : ℂ) = d (q t) from Complex.ext rfl rfl,
        d.symm_apply_apply]
    exact (congrArg (fun z : ℍ => (e (p z)).val) hPt).symm.trans
      (original_cusp_rendered_point γ P L hL hForm flip (ρ t) (θ t))
  have hρ : ContDiff ℝ ∞ ρ := Complex.imCLM.contDiff.comp hdf
  have hAngle : ContDiff ℝ ∞ (Complex.reCLM ∘ (⇑d ∘ q)) :=
    Complex.reCLM.contDiff.comp hdf
  have hθ : ContDiff ℝ ∞ θ := hAngle
  exact meridian_switches_of_original_cyclic_polar_expression f m hf hp hSimple hJ L hL s
    ρ θ id hρ hθ
    continuous_id (Or.inl strictMono_id) hF
    (fun r => original_cusp_rendered_point γ P L hL hForm flip r s) hTrans

/-- More than one contact of the actual physical cyclic cusp meridian
selects a clean cap within the rendered shell of the literal original
outer contour and its round reference. -/
theorem exists_actual_clean_original_cusp_radial_cap
    (γ P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (s R : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let e := original_cusp_jordan_rendering γ P L hL hForm flip
    let f (t : ℝ) := (e (πK (q t))).val
    let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    let m (r : ℝ) := (e (ray r)).val
    let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) →
    (0 : Plane) ∈ inside (range f) → (∀ t, Real.exp R < ‖f t‖) →
    (∀ (t : ℝ) (n : ℤ), (originalCuspSecantChart P flip (q t)).re = s+(n:ℝ)*L →
      deriv (fun x => (originalCuspSecantChart P flip (q x)).re) t ≠ 0) → E.Finite → 1 < E.ncard →
    ∃ a b l r : ℝ, a < b ∧ b < a+1 ∧ l < r ∧
      ((m l = f a ∧ m r = f b) ∨ (m l = f b ∧ m r = f a)) ∧
      IsCrosscut (range f) (m '' Icc l r) (f a) (f b) ∧
      IsJordanCurve (f '' Icc a b ∪ (m '' Icc l r)) ∧
      closedRegion (f '' Icc a b ∪ (m '' Icc l r)) ⊆ closedRegion (range f) \ closedBall 0 (Real.exp R) ∧
      Disjoint (Ioo a b) (f ⁻¹' range m) ∧ Disjoint (m '' Ioo l r) (range f) := by
  let πK := OrbitSurface.projection (Subgroup.zpowers γ)
  let e := original_cusp_jordan_rendering γ P L hL hForm flip
  let f (t : ℝ) := (e (πK (q t))).val
  let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
  let m (r : ℝ) := (e (ray r)).val
  let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
  change Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) →
    (0 : Plane) ∈ inside (range f) → (∀ t, Real.exp R < ‖f t‖) → _
  intro hp hSimple hJ hOrigin hOuter hTrans hFin hTwo
  have hRender : Injective (fun p : OrbitSurface (Subgroup.zpowers γ) => (e p).val) :=
    Subtype.val_injective.comp e.injective
  have hEvent (t : ℝ) : f t ∈ range m ↔ πK (q t) ∈ range ray := by
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,hRender hr⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,congrArg (fun p => (e p).val) hr⟩
  have hFin' : (Ico (0 : ℝ) 1 ∩ f ⁻¹' range m).Finite := hFin.subset
    (fun _ h => ⟨h.1,(hEvent _).mp h.2⟩)
  obtain ⟨x,hx,y,hy,hxy⟩ := (one_lt_ncard hFin).mp hTwo
  obtain ⟨l,hl⟩ := (hEvent x).mpr hx.2
  obtain ⟨r,hr⟩ := (hEvent y).mpr hy.2
  have hne : l ≠ r := fun h => hxy (hSimple hx.1 hy.1 (hl.symm.trans (h ▸ hr)))
  have hTwo' : ∃ l r : ℝ, l < r ∧ m l ∈ range f ∧ m r ∈ range f := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨l,r,h,⟨x,hl.symm⟩,⟨y,hr.symm⟩⟩
    · exact ⟨r,l,h,⟨y,hr.symm⟩,⟨x,hl.symm⟩⟩
  have hq' : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hf : Continuous f := continuous_subtype_val.comp
    (e.continuous.comp ((OrbitSurface.continuous_projection _).comp hq'))
  have hray := actual_cusp_chart_meridian_isClosedEmbedding γ P L hForm flip s
  have hm : Continuous m := continuous_subtype_val.comp (e.continuous.comp hray.continuous)
  have hmi : Injective m := hRender.comp hray.injective
  have hSwitch : MeridianSwitchesOriginalJordan m (range f) :=
    actual_cusp_rendered_meridian_switch γ P L hL hForm flip s q hq hp hSimple hJ hTrans
  have ⟨hNorm,hSegment⟩ := original_cusp_rendered_meridian_segment γ P L hL hForm flip s
  exact exists_clean_original_cap_of_two_radial_meridian_contacts f m hf hp hSimple hJ hOrigin R hOuter
    hm hmi hNorm hSegment hSwitch hFin' hTwo'


end WP.Spectral.RelativeGeodesic
