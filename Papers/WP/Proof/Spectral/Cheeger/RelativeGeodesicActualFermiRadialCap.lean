import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalClosedCyclicMeridians
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysicalMeridianSwitch
import Papers.WP.Proof.Topology.Crosscut.UnitDiskCoordinates

/-! An originally parameterized contour with more than one actual Fermi
cyclic meridian contact has a clean radial cap with literal original feet. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- This is the original physical cyclic rendering in the plane used by
the Jordan and meridian cap constructions. -/
def original_fermi_jordan_rendering (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) :
    OrbitSurface (Subgroup.zpowers γ) ≃ₜ {x : Plane // x ≠ 0} :=
  let E := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  (original_fermi_polar_chart γ hγ false).trans (E.subtype (fun z : ℂ => by
    change z ≠ 0 ↔ E z ≠ 0
    rw [← WP.Topology.DiskCrosscut.complexPlane_zero]
    exact not_congr E.injective.eq_iff.symm))

/-- The real radius of the actual fixed-angle meridian is the literal
positive polar parameter in the original rendered punctured plane. -/
theorem original_fermi_rendered_meridian_segment (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (s : ℝ) :
    let P := conjugator γ hγ
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let e := original_fermi_jordan_rendering γ hγ
    let ray (r : ℝ) := (e (πK (P • fermiPoint r s))).val
    (∀ r, ‖ray r‖ = Real.exp r) ∧
    (∀ a b : ℝ, a ≤ b → ray '' Icc a b = segment ℝ (ray a) (ray b)) := by
  let P := conjugator γ hγ
  let πK := OrbitSurface.projection (Subgroup.zpowers γ)
  let e := original_fermi_jordan_rendering γ hγ
  let ray (r : ℝ) := (e (πK (P • fermiPoint r s))).val
  let E := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  let L := translationLength γ
  let c := AddCircle.homeomorphCircle (translationLength_pos γ hγ).ne' (s : AddCircle L)
  let w := E (c : ℂ)
  have hPoint (r : ℝ) : ray r = Real.exp r • w := by
    change E ((original_fermi_polar_chart γ hγ false (πK (P • fermiPoint r s))).val) = _
    rw [original_fermi_polar_chart_point]
    exact Complex.orthonormalBasisOneI.repr.map_smul _ _
  refine ⟨?_,?_⟩
  · intro r
    change ‖E ((original_fermi_polar_chart γ hγ false (πK (P • fermiPoint r s))).val)‖ = _
    rw [WP.Topology.DiskCrosscut.complexPlane_norm]
    exact original_fermi_polar_chart_norm γ hγ false r s
  · intro a b hab
    change ray '' Icc a b = segment ℝ (ray a) (ray b)
    let A : ℝ →ᵃ[ℝ] Plane := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight w).toAffineMap
    have he : ray = A ∘ Real.exp := funext hPoint
    have hInterval : Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by
      rw [← uIcc_of_le hab, ← uIcc_of_le (Real.exp_le_exp.mpr hab)]
      exact Real.continuous_exp.continuousOn.image_uIcc_of_monotoneOn (Real.exp_strictMono.monotone.monotoneOn _)
    rw [he,Set.image_comp,hInterval,←uIcc_of_le (Real.exp_le_exp.mpr hab),←segment_eq_uIcc,image_segment]
    rfl

/-- More than one contact of the actual physical cyclic Fermi meridian
selects a clean cap within the rendered shell of the literal original
outer contour and its round reference. -/
theorem exists_actual_clean_original_fermi_radial_cap
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (s R : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    let P := conjugator γ hγ
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let e := original_fermi_jordan_rendering γ hγ
    let f (t : ℝ) := (e (πK (q t))).val
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let m (r : ℝ) := (e (ray r)).val
    let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    Periodic f 1 → InjOn f (Ico (0 : ℝ) 1) → IsJordanCurve (range f) →
    (0 : Plane) ∈ inside (range f) → (∀ t, Real.exp R < ‖f t‖) →
    (∀ (t : ℝ) (n : ℤ), (originalFermiSecantChart P (q t)).re = s+(n:ℝ)*translationLength γ →
      deriv (fun x => (originalFermiSecantChart P (q x)).re) t ≠ 0) → E.Finite → 1 < E.ncard →
    ∃ a b l r : ℝ, a < b ∧ b < a+1 ∧ l < r ∧
      ((m l = f a ∧ m r = f b) ∨ (m l = f b ∧ m r = f a)) ∧
      IsCrosscut (range f) (m '' Icc l r) (f a) (f b) ∧
      IsJordanCurve (f '' Icc a b ∪ (m '' Icc l r)) ∧
      closedRegion (f '' Icc a b ∪ (m '' Icc l r)) ⊆ closedRegion (range f) \ closedBall 0 (Real.exp R) ∧
      Disjoint (Ioo a b) (f ⁻¹' range m) ∧ Disjoint (m '' Ioo l r) (range f) := by
  let P := conjugator γ hγ
  let πK := OrbitSurface.projection (Subgroup.zpowers γ)
  let e := original_fermi_jordan_rendering γ hγ
  let f (t : ℝ) := (e (πK (q t))).val
  let ray (r : ℝ) := πK (P • fermiPoint r s)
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
  have hray := (actual_fermi_cyclic_meridian_isClosedEmbedding γ hγ s)
  have hm : Continuous m := continuous_subtype_val.comp (e.continuous.comp hray.continuous)
  have hmi : Injective m := hRender.comp hray.injective
  have hSwitch : MeridianSwitchesOriginalJordan m (range f) :=
    actual_fermi_polar_meridian_switches_original_contour γ hγ false s q hq hp hSimple hJ hTrans
  have ⟨hNorm,hSegment⟩ := original_fermi_rendered_meridian_segment γ hγ s
  exact exists_clean_original_cap_of_two_radial_meridian_contacts f m hf hp hSimple hJ hOrigin R hOuter
    hm hmi hNorm hSegment hSwitch hFin' hTwo'


end WP.Spectral.RelativeGeodesic
