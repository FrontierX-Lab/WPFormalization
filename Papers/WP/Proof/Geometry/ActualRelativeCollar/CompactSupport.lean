import Papers.WP.Proof.Geometry.ActualRelativeCollar.RadialChoice

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RelativeCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev groupStandardWidth (c : Classes.Primitive Γ) : ℝ :=
  Real.arsinh (1/Real.sinh (translationLength (classDeck Γ c)/2))

/-- The full original standard strip, not only the smaller protected buffer. -/
lemma groupStandard_coordinates_injective (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) :
    InjOn (actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)))
      (Ioo (-groupStandardWidth Γ c) (groupStandardWidth Γ c) ×ˢ Ico (0:ℝ) 1) := by
  exact actual_simple_collar_map_injective Γ
    (primitiveLoop Γ (Classes.representative Γ c))
    (WP.Geometry.HyperbolicThin.raw_short_primitiveLoop_simple Γ _ (hc.trans_lt collarDelta_lt_half))
    (primitiveLift Γ (Classes.representative Γ c)) (fun _ => rfl)
    (classDeck Γ c) (primitiveLift_endpoints Γ (Classes.representative Γ c))
    (classDeck_hyperbolic Γ c) (groupStandardWidth Γ c) le_rfl

lemma groupPeriodCoordinate_radial_standard (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (r theta : ℝ)
    (hr : r ∈ Ioo (-groupStandardWidth Γ c) (groupStandardWidth Γ c))
    (hq : actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta) ∈ classBufferedRegion Γ c) :
    (groupPeriodCoordinate Γ c _ hq).1 = r := by
  have hinj := groupStandard_coordinates_injective Γ c hc
  have hspec := groupPeriodCoordinate_spec Γ c _ hq
  have hbuf := buffer_inside_standard_width _ (groupPeriodCoordinate Γ c _ hq).1
    (translationLength_pos _ (classDeck_hyperbolic Γ c))
    (by rw [classDeck_length]; exact hc.trans collarDelta_lt_half.le) hspec.1.1
  have hperiod : actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,Int.fract theta) =
    actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta) := by
    simpa only [Int.fract,mul_one] using
      (class_buffer_period_one Γ c r).sub_int_mul_eq (x:=theta) (Int.floor theta)
  have hp : groupPeriodCoordinate Γ c _ hq ∈
      Ioo (-groupStandardWidth Γ c) (groupStandardWidth Γ c) ×ˢ Ico (0:ℝ) 1 := ⟨hbuf,hspec.1.2⟩
  have hfract : (r,Int.fract theta) ∈
      Ioo (-groupStandardWidth Γ c) (groupStandardWidth Γ c) ×ˢ Ico (0:ℝ) 1 :=
    ⟨hr,Int.fract_nonneg _,Int.fract_lt_one _⟩
  exact congrArg Prod.fst (hinj hp hfract (hspec.2.trans hperiod.symm))

/-- Exact formula on the entire genuine standard collar. Points outside
this collar are not asserted to have the same radial coordinate. -/
theorem groupRelativeFactor_standard_point (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (r theta : ℝ)
    (hr : r ∈ Ioo (-groupStandardWidth Γ c) (groupStandardWidth Γ c)) :
    groupRelativeFactor Γ c (actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta)) =
    (inflatedDensity collarB (oldFermiDensity (translationLength (classDeck Γ c)) r) /
      oldFermiDensity (translationLength (classDeck Γ c)) r)^2 := by
  classical
  by_cases hq : actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta) ∈ classBufferedRegion Γ c
  · rw [groupRelativeFactor,dite_eq_left hq,groupPeriodCoordinate_radial_standard Γ c hc r theta hr hq]
  · have hbig : 6*collarB < oldFermiDensity (translationLength (classDeck Γ c)) r := by
      by_contra h
      exact hq ⟨(r,theta),le_of_not_gt h,rfl⟩
    have he := inflated_density_eq_old collarB _ collarB_positive (by linarith [collarB_positive] :
      3*collarB ≤ oldFermiDensity (translationLength (classDeck Γ c)) r)
    rw [groupRelativeFactor_eq_one_outside Γ c _ hq,he,div_self
      (old_fermi_density_pos _ r (translationLength_pos _ (classDeck_hyperbolic Γ c))).ne',one_pow]

/-- A closed inner FOUR-b set on the same actual quotient. The profile is
already old outside THREE-b, leaving a genuine open gluing buffer. -/
def groupInnerRegion (c : Classes.Primitive Γ) : Set (OrbitSurface Γ) :=
  actualFermiMap Γ
    (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
    (translationLength (classDeck Γ c)) ''
      {p : ℝ × ℝ | oldFermiDensity (translationLength (classDeck Γ c)) p.1 ≤ 4*collarB}

lemma groupInner_subset_buffer (c : Classes.Primitive Γ) :
    groupInnerRegion Γ c ⊆ classBufferedRegion Γ c := by
  apply Set.image_mono
  intro p hp
  change oldFermiDensity _ p.1 ≤ 4*collarB at hp
  change oldFermiDensity _ p.1 ≤ 6*collarB
  linarith [collarB_positive]

lemma groupInner_compact (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) : IsCompact (groupInnerRegion Γ c) := by
  let ell := translationLength (classDeck Γ c)
  let S : Set ℝ := {r | oldFermiDensity ell r ≤ 4*collarB}
  have hSclosed : IsClosed S :=
    isClosed_le (continuous_const.mul Real.continuous_cosh) continuous_const
  have hSsub : S ⊆ Icc (-groupStandardWidth Γ c) (groupStandardWidth Γ c) := by
    intro r hr
    change oldFermiDensity ell r ≤ 4*collarB at hr
    have hbuf : oldFermiDensity ell r ≤ 6*collarB := by linarith [collarB_positive]
    have h := buffer_inside_standard_width ell r
      (translationLength_pos _ (classDeck_hyperbolic Γ c))
      (by dsimp only [ell]; rw [classDeck_length]; exact hc.trans collarDelta_lt_half.le) hbuf
    exact ⟨h.1.le,h.2.le⟩
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed hSsub
  have heq : groupInnerRegion Γ c = actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c)) ell ''
      (S ×ˢ Icc (0:ℝ) 1) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      refine ⟨(p.1,Int.fract p.2),⟨hp,(Int.fract_nonneg _),(Int.fract_lt_one _).le⟩,?_⟩
      simpa only [Int.fract,mul_one] using
        (class_buffer_period_one Γ c p.1).sub_int_mul_eq (x:=p.2) (Int.floor p.2)
    · exact Set.image_mono (fun _ hp => hp.1)
  rw [heq]
  exact (hS.prod isCompact_Icc).image (actual_fermi_map_continuous Γ _ ell)

lemma groupRelativeFactor_eq_one_off_inner (c : Classes.Primitive Γ)
    (q : OrbitSurface Γ) (hq : q ∉ groupInnerRegion Γ c) : groupRelativeFactor Γ c q = 1 := by
  classical
  by_cases hbuf : q ∈ classBufferedRegion Γ c
  · have hp := groupPeriodCoordinate_spec Γ c q hbuf
    have hbig : 4*collarB < oldFermiDensity (translationLength (classDeck Γ c))
        (groupPeriodCoordinate Γ c q hbuf).1 := by
      by_contra h
      exact hq ⟨groupPeriodCoordinate Γ c q hbuf,le_of_not_gt h,hp.2⟩
    rw [groupRelativeFactor,dite_eq_left hbuf,
      inflated_density_eq_old _ _ collarB_positive (by linarith [collarB_positive]),div_self
      (old_fermi_density_pos _ _ (translationLength_pos _ (classDeck_hyperbolic Γ c))).ne',one_pow]
  · exact groupRelativeFactor_eq_one_outside Γ c q hbuf

/-- Compact support is proved on the ORIGINAL quotient, including the
closed seam, before any smoothness or new metric is asserted. -/
theorem groupRelativeFactor_sub_one_hasCompactSupport (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) :
    HasCompactSupport (fun q => groupRelativeFactor Γ c q - 1) := by
  apply HasCompactSupport.of_support_subset_isCompact (groupInner_compact Γ c hc)
  intro q hq
  by_contra hnot
  exact hq (sub_eq_zero.mpr (groupRelativeFactor_eq_one_off_inner Γ c q hnot))

lemma groupRelativeFactor_eventually_one_off_inner (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (q : OrbitSurface Γ)
    (hq : q ∉ groupInnerRegion Γ c) : groupRelativeFactor Γ c =ᶠ[𝓝 q] fun _ => 1 := by
  filter_upwards [(groupInner_compact Γ c hc).isClosed.isOpen_compl.mem_nhds hq] with x hx
  exact groupRelativeFactor_eq_one_off_inner Γ c x hx

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

abbrev standardWidth (c : Classes.Primitive C.lift.group) : ℝ :=
  Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2))

lemma standard_coordinates_injective (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) :
    InjOn (actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)))
      (Ioo (-standardWidth C c) (standardWidth C c) ×ˢ Ico (0:ℝ) 1) :=
  groupStandard_coordinates_injective C.lift.group c hc

lemma periodCoordinate_radial_standard (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) (r theta : ℝ)
    (hr : r ∈ Ioo (-standardWidth C c) (standardWidth C c))
    (hq : actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) (r,theta) ∈ classBufferedRegion C.lift.group c) :
    (periodCoordinate C c _ hq).1 = r :=
  groupPeriodCoordinate_radial_standard C.lift.group c hc r theta hr hq

theorem relativeFactor_standard_point (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) (r theta : ℝ)
    (hr : r ∈ Ioo (-standardWidth C c) (standardWidth C c)) :
    relativeFactor C c (actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) (r,theta)) =
    (inflatedDensity collarB (oldFermiDensity (translationLength (classDeck C.lift.group c)) r) /
      oldFermiDensity (translationLength (classDeck C.lift.group c)) r)^2 :=
  groupRelativeFactor_standard_point C.lift.group c hc r theta hr

def innerRegion (c : Classes.Primitive C.lift.group) : Set (OrbitSurface C.lift.group) :=
  actualFermiMap C.lift.group
    (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
    (translationLength (classDeck C.lift.group c)) ''
      {p : ℝ × ℝ | oldFermiDensity (translationLength (classDeck C.lift.group c)) p.1 ≤ 4*collarB}

lemma inner_subset_buffer (c : Classes.Primitive C.lift.group) :
    innerRegion C c ⊆ classBufferedRegion C.lift.group c :=
  groupInner_subset_buffer C.lift.group c

lemma inner_compact (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) : IsCompact (innerRegion C c) :=
  groupInner_compact C.lift.group c hc

lemma relativeFactor_eq_one_off_inner (c : Classes.Primitive C.lift.group)
    (q : OrbitSurface C.lift.group) (hq : q ∉ innerRegion C c) : relativeFactor C c q = 1 :=
  groupRelativeFactor_eq_one_off_inner C.lift.group c q hq

theorem relativeFactor_sub_one_hasCompactSupport (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) :
    HasCompactSupport (fun q => relativeFactor C c q - 1) :=
  groupRelativeFactor_sub_one_hasCompactSupport C.lift.group c hc

lemma relativeFactor_eventually_one_off_inner (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) (q : OrbitSurface C.lift.group)
    (hq : q ∉ innerRegion C c) : relativeFactor C c =ᶠ[𝓝 q] fun _ => 1 :=
  groupRelativeFactor_eventually_one_off_inner C.lift.group c hc q hq
end WP.V5.Spectral.RelativeCollar
