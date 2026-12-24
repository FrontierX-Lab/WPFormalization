import Papers.WP.Proof.Geometry.ActualShortCollarSelection.PeriodBuffer

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RelativeCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev groupPeriodBox (c : Classes.Primitive Γ) : Set (ℝ × ℝ) :=
  {r : ℝ | oldFermiDensity (translationLength (classDeck Γ c)) r ≤ 6*collarB} ×ˢ Ico (0:ℝ) 1

lemma groupExists_period_coordinate (c : Classes.Primitive Γ)
    (q : OrbitSurface Γ) (hq : q ∈ classBufferedRegion Γ c) :
    ∃ p ∈ groupPeriodBox Γ c, actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) p = q := by
  change q ∈ actualFermiMap Γ _ _ '' groupPeriodBox Γ c
  rwa [←class_buffer_eq_period_image Γ c]

/-- The original actual period-strip preimage, constructed from its full
image theorem. Radial uniqueness is proved below, not a new data field. -/
def groupPeriodCoordinate (c : Classes.Primitive Γ) (q : OrbitSurface Γ)
    (hq : q ∈ classBufferedRegion Γ c) : ℝ × ℝ :=
  Classical.choose (groupExists_period_coordinate Γ c q hq)

lemma groupPeriodCoordinate_spec (c : Classes.Primitive Γ) (q : OrbitSurface Γ)
    (hq : q ∈ classBufferedRegion Γ c) :
    groupPeriodCoordinate Γ c q hq ∈ groupPeriodBox Γ c ∧
      actualFermiMap Γ
        (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
        (translationLength (classDeck Γ c)) (groupPeriodCoordinate Γ c q hq) = q :=
  Classical.choose_spec (groupExists_period_coordinate Γ c q hq)

lemma groupPeriodCoordinate_radial (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck Γ c)) r ≤ 6*collarB)
    (hq : actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta) ∈ classBufferedRegion Γ c) :
    (groupPeriodCoordinate Γ c _ hq).1 = r := by
  have hinj := short_buffer_coordinates_injective Γ c hc
  have hspec := groupPeriodCoordinate_spec Γ c _ hq
  have hperiod : actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,Int.fract theta) =
    actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta) := by
    simpa only [Int.fract,mul_one] using
      (class_buffer_period_one Γ c r).sub_int_mul_eq (x:=theta) (Int.floor theta)
  have hfract : (r,Int.fract theta) ∈ groupPeriodBox Γ c :=
    ⟨hr,Int.fract_nonneg _,Int.fract_lt_one _⟩
  have heq := hinj hspec.1 hfract (hspec.2.trans hperiod.symm)
  exact congrArg Prod.fst heq

/-- The genuine relative tensor factor F^2/f^2 on the actual quotient,
equal to one outside the protected physical buffer. No smoothness or
measure identity is assumed in this definition. -/
def groupRelativeFactor (c : Classes.Primitive Γ) (q : OrbitSurface Γ) : ℝ := by
  classical
  exact if hq : q ∈ classBufferedRegion Γ c then
    (inflatedDensity collarB
      (oldFermiDensity (translationLength (classDeck Γ c)) (groupPeriodCoordinate Γ c q hq).1) /
      oldFermiDensity (translationLength (classDeck Γ c)) (groupPeriodCoordinate Γ c q hq).1)^2
    else 1

lemma groupRelativeFactor_ge_one (c : Classes.Primitive Γ) (q : OrbitSurface Γ) :
    1 ≤ groupRelativeFactor Γ c q := by
  classical
  by_cases hq : q ∈ classBufferedRegion Γ c
  · rw [groupRelativeFactor,dite_eq_left hq]
    have hpos := old_fermi_density_pos _ (groupPeriodCoordinate Γ c q hq).1
      (translationLength_pos _ (classDeck_hyperbolic Γ c))
    have hlarge := (inflated_density_bounds collarB
      (oldFermiDensity (translationLength (classDeck Γ c)) (groupPeriodCoordinate Γ c q hq).1)
      collarB_positive).2.1
    have hr : 1 ≤ inflatedDensity collarB
        (oldFermiDensity (translationLength (classDeck Γ c)) (groupPeriodCoordinate Γ c q hq).1) /
        oldFermiDensity (translationLength (classDeck Γ c)) (groupPeriodCoordinate Γ c q hq).1 :=
      (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hlarge)
    nlinarith
  · rw [groupRelativeFactor,dite_eq_right hq]

lemma groupRelativeFactor_positive (c : Classes.Primitive Γ) (q : OrbitSurface Γ) :
    0 < groupRelativeFactor Γ c q := lt_of_lt_of_le (by norm_num) (groupRelativeFactor_ge_one Γ c q)

lemma groupRelativeFactor_eq_one_outside (c : Classes.Primitive Γ) (q : OrbitSurface Γ)
    (hq : q ∉ classBufferedRegion Γ c) : groupRelativeFactor Γ c q = 1 := by
  rw [groupRelativeFactor,dite_eq_right hq]

/-- Exact original relative factor at EVERY physical angular point,
including the seam and both closed radial buffer endpoints. -/
theorem groupRelativeFactor_actual_point (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck Γ c)) r ≤ 6*collarB) :
    groupRelativeFactor Γ c (actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta)) =
    (inflatedDensity collarB (oldFermiDensity (translationLength (classDeck Γ c)) r) /
      oldFermiDensity (translationLength (classDeck Γ c)) r)^2 := by
  have hq : actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) (r,theta) ∈ classBufferedRegion Γ c :=
    ⟨(r,theta),hr,rfl⟩
  rw [groupRelativeFactor,dite_eq_left hq,groupPeriodCoordinate_radial Γ c hc r theta hr hq]

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

abbrev periodBox (c : Classes.Primitive C.lift.group) : Set (ℝ × ℝ) :=
  {r : ℝ | oldFermiDensity (translationLength (classDeck C.lift.group c)) r ≤ 6*collarB} ×ˢ Ico (0:ℝ) 1

lemma exists_period_coordinate (c : Classes.Primitive C.lift.group)
    (q : OrbitSurface C.lift.group) (hq : q ∈ classBufferedRegion C.lift.group c) :
    ∃ p ∈ periodBox C c, actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) p = q :=
  groupExists_period_coordinate C.lift.group c q hq

def periodCoordinate (c : Classes.Primitive C.lift.group) (q : OrbitSurface C.lift.group)
    (hq : q ∈ classBufferedRegion C.lift.group c) : ℝ × ℝ :=
  Classical.choose (exists_period_coordinate C c q hq)

lemma periodCoordinate_spec (c : Classes.Primitive C.lift.group) (q : OrbitSurface C.lift.group)
    (hq : q ∈ classBufferedRegion C.lift.group c) :
    periodCoordinate C c q hq ∈ periodBox C c ∧
      actualFermiMap C.lift.group
        (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
        (translationLength (classDeck C.lift.group c)) (periodCoordinate C c q hq) = q :=
  groupPeriodCoordinate_spec C.lift.group c q hq

lemma periodCoordinate_radial (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck C.lift.group c)) r ≤ 6*collarB)
    (hq : actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) (r,theta) ∈ classBufferedRegion C.lift.group c) :
    (periodCoordinate C c _ hq).1 = r :=
  groupPeriodCoordinate_radial C.lift.group c hc r theta hr hq

def relativeFactor (c : Classes.Primitive C.lift.group) (q : OrbitSurface C.lift.group) : ℝ := by
  classical
  exact if hq : q ∈ classBufferedRegion C.lift.group c then
    (inflatedDensity collarB
      (oldFermiDensity (translationLength (classDeck C.lift.group c)) (periodCoordinate C c q hq).1) /
      oldFermiDensity (translationLength (classDeck C.lift.group c)) (periodCoordinate C c q hq).1)^2
    else 1

lemma relativeFactor_ge_one (c : Classes.Primitive C.lift.group) (q : OrbitSurface C.lift.group) :
    1 ≤ relativeFactor C c q :=
  groupRelativeFactor_ge_one C.lift.group c q

lemma relativeFactor_positive (c : Classes.Primitive C.lift.group) (q : OrbitSurface C.lift.group) :
    0 < relativeFactor C c q :=
  groupRelativeFactor_positive C.lift.group c q

lemma relativeFactor_eq_one_outside (c : Classes.Primitive C.lift.group) (q : OrbitSurface C.lift.group)
    (hq : q ∉ classBufferedRegion C.lift.group c) : relativeFactor C c q = 1 :=
  groupRelativeFactor_eq_one_outside C.lift.group c q hq

theorem relativeFactor_actual_point (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck C.lift.group c)) r ≤ 6*collarB) :
    relativeFactor C c (actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) (r,theta)) =
    (inflatedDensity collarB (oldFermiDensity (translationLength (classDeck C.lift.group c)) r) /
      oldFermiDensity (translationLength (classDeck C.lift.group c)) r)^2 :=
  groupRelativeFactor_actual_point C.lift.group c hc r theta hr
end WP.V5.Spectral.RelativeCollar
