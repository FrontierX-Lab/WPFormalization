import Papers.WP.Proof.Geometry.ActualRelativeCollar.CompactSupport
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RelativeCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff

/-- Genuine radial coordinate of the original H2 axis frame. -/
def frameRadial (P : SL(2,ℝ)) (z : ℍ) : ℝ :=
  Real.arsinh ((P⁻¹ • z).re/(P⁻¹ • z).im)

lemma frameRadial_smooth (P : SL(2,ℝ)) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (frameRadial P) := by
  have hcoe : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ω ((↑) : ℍ → ℂ) :=
    fun z => real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)
  have hr := Complex.reCLM.contMDiff.comp hcoe
  have hi := Complex.imCLM.contMDiff.comp hcoe
  have hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞)
      (fun z : ℍ => Real.arsinh (z.re/z.im)) := by
    intro z
    exact Real.contDiff_arsinh.contDiffAt.comp_contMDiffAt
      ((hr z).of_le (by simp) |>.div₀ ((hi z).of_le (by simp)) z.im_ne_zero)
  intro z
  exact (hf (P⁻¹ • z)).comp z ((real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiff_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) z)).of_le (by simp))

/-- The smooth explicit F^2/f^2 formula in any actual SL axis frame. -/
def frameFactor (P : SL(2,ℝ)) (ell : ℝ) (z : ℍ) : ℝ :=
  (inflatedDensity collarB (oldFermiDensity ell (frameRadial P z)) /
    oldFermiDensity ell (frameRadial P z))^2

lemma frameFactor_smooth (P : SL(2,ℝ)) (ell : ℝ) (hell : 0 < ell) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (frameFactor P ell) := by
  have hf : ContDiff ℝ (⊤:ℕ∞) (fun r : ℝ =>
      (inflatedDensity collarB (oldFermiDensity ell r)/oldFermiDensity ell r)^2) := by
    exact ((inflated_fermi_smooth collarB ell).div
      (contDiff_const.mul Real.contDiff_cosh) (fun r => (old_fermi_density_pos ell r hell).ne')).pow 2
  exact fun z => hf.contDiffAt.comp_contMDiffAt (frameRadial_smooth P z)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- For each point of the compact inner region, the SAME actual lifted
relative factor equals an explicit smooth axis formula on a neighborhood.
The deck is obtained from equality of actual quotient projections. -/
lemma groupRelativeFactor_upstairs_germ (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (x : ℍ)
    (hx : OrbitSurface.projection Γ x ∈ groupInnerRegion Γ c) :
    ∃ P : SL(2,ℝ),
      (fun z : ℍ => groupRelativeFactor Γ c (OrbitSurface.projection Γ z)) =ᶠ[𝓝 x]
        frameFactor P (translationLength (classDeck Γ c)) := by
  obtain ⟨p,hp,hproj⟩ := hx
  let ell := translationLength (classDeck Γ c)
  let A := conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c)
  have hell : 0 < ell := translationLength_pos _ (classDeck_hyperbolic Γ c)
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hproj
  change (g:SL(2,ℝ)) • (A • fermiPoint p.1 (ell*p.2)) = x at hg
  let P : SL(2,ℝ) := (g:SL(2,ℝ))*A
  let e : (ℝ × ℝ) ≃ₜ ℍ := (physicalFermiHomeomorph ell hell.ne').trans (Homeomorph.smul P)
  have he : e p = x := by
    change P • fermiPoint p.1 (ell*p.2) = x
    simpa only [P,mul_smul] using hg
  have hrad : ∀z : ℍ, (e.symm z).1 = frameRadial P z := fun _ => rfl
  have hnear : ∀ᶠ z in 𝓝 x, oldFermiDensity ell (e.symm z).1 < 6*collarB := by
    have hcont : Continuous (fun z : ℍ => oldFermiDensity ell (e.symm z).1) :=
      continuous_const.mul (Real.continuous_cosh.comp e.symm.continuous.fst)
    have heinv : e.symm x = p := e.symm_apply_eq.mpr he.symm
    have hlt : oldFermiDensity ell (e.symm x).1 < 6*collarB := by
      rw [heinv]
      change oldFermiDensity ell p.1 ≤ 4*collarB at hp
      linarith [collarB_positive]
    exact hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)
  refine ⟨P,?_⟩
  filter_upwards [hnear] with z hz
  have hez : z = (g:SL(2,ℝ)) • (A • fermiPoint (e.symm z).1 (ell*(e.symm z).2)) := by
    have hh := (e.apply_symm_apply z).symm
    change z = P • fermiPoint (e.symm z).1 (ell*(e.symm z).2) at hh
    simpa only [P,mul_smul] using hh
  have hval := groupRelativeFactor_actual_point Γ c hc (e.symm z).1 (e.symm z).2 hz.le
  have hprojz : OrbitSurface.projection Γ z =
      actualFermiMap Γ A ell (e.symm z) := by
    calc
      _ = OrbitSurface.projection Γ ((g:SL(2,ℝ)) •
          (A • fermiPoint (e.symm z).1 (ell*(e.symm z).2))) := congrArg _ hez
      _ = _ := OrbitSurface.projection_smul Γ g _
  rw [hprojz,hval]
  rw [frameFactor,←hrad]

/-- Actual REAL C-infinity on the unchanged original H2 lift. Angular
representative choices disappear from the germ; off the inner compact set
the factor is locally exactly one. -/
theorem groupRelativeFactor_upstairs_smooth (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞)
      (fun z : ℍ => groupRelativeFactor Γ c (OrbitSurface.projection Γ z)) := by
  intro x
  by_cases hx : OrbitSurface.projection Γ x ∈ groupInnerRegion Γ c
  · obtain ⟨P,hgerm⟩ := groupRelativeFactor_upstairs_germ Γ c hc x hx
    exact (frameFactor_smooth P _ (translationLength_pos _
      (classDeck_hyperbolic Γ c)) x).congr_of_eventuallyEq hgerm
  · have h := groupRelativeFactor_eventually_one_off_inner Γ c hc _ hx
    have hgerm : (fun z : ℍ => groupRelativeFactor Γ c (OrbitSurface.projection Γ z)) =ᶠ[𝓝 x]
        (fun _ => (1:ℝ)) := (OrbitSurface.continuous_projection Γ).continuousAt.eventually h
    exact contMDiffAt_const.congr_of_eventuallyEq hgerm
/-- Smoothness descends through the original analytic covering charts.
No new quotient chart or smoothness predicate is installed. -/
theorem groupRelativeFactor_smooth (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (groupRelativeFactor Γ c) := by
  intro q
  obtain ⟨a,ha⟩ := OrbitSurface.projection_surjective Γ q
  let l := OrbitSurface.localInverse Γ a
  have hq : q ∈ l.source := by
    rw [←ha]
    exact (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hl := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hq)).of_le
    (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
  have hs := (groupRelativeFactor_upstairs_smooth Γ c hc (l q)).comp q hl
  apply hs.congr_of_eventuallyEq
  filter_upwards [l.open_source.mem_nhds hq] with z hz
  have he : OrbitSurface.projection Γ (l z) = z := by
    simpa only [l,OrbitSurface.localInverse_symm] using l.left_inv hz
  simp only [Function.comp_apply,he]

lemma groupRelativeFactor_continuous (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) : Continuous (groupRelativeFactor Γ c) :=
  (groupRelativeFactor_smooth Γ c hc).continuous

lemma groupRelativeFactor_measurable (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) : Measurable (groupRelativeFactor Γ c) :=
  (groupRelativeFactor_continuous Γ c hc).measurable

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

lemma relativeFactor_upstairs_germ (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) (x : ℍ)
    (hx : OrbitSurface.projection C.lift.group x ∈ innerRegion C c) :
    ∃ P : SL(2,ℝ),
      (fun z : ℍ => relativeFactor C c (OrbitSurface.projection C.lift.group z)) =ᶠ[𝓝 x]
        frameFactor P (translationLength (classDeck C.lift.group c)) :=
  groupRelativeFactor_upstairs_germ C.lift.group c hc x hx

theorem relativeFactor_upstairs_smooth (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞)
      (fun z : ℍ => relativeFactor C c (OrbitSurface.projection C.lift.group z)) :=
  groupRelativeFactor_upstairs_smooth C.lift.group c hc

theorem relativeFactor_smooth (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (relativeFactor C c) :=
  groupRelativeFactor_smooth C.lift.group c hc

lemma relativeFactor_continuous (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) : Continuous (relativeFactor C c) :=
  groupRelativeFactor_continuous C.lift.group c hc

lemma relativeFactor_measurable (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) : Measurable (relativeFactor C c) :=
  groupRelativeFactor_measurable C.lift.group c hc
end WP.V5.Spectral.RelativeCollar
