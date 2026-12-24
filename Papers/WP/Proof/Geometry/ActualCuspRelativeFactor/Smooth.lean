import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Factor
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff

lemma heightRatio_frame_smooth (P : SL(2,ℝ)) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (fun z : ℍ => heightRatio ((P⁻¹ • z).im)) := by
  have hcoe : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ω ((↑) : ℍ → ℂ) :=
    fun z => real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)
  have hi := Complex.imCLM.contMDiff.comp hcoe
  intro z
  have hP := real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiff_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) z)
  have hh := (heightRatio_smoothAt _ (P⁻¹ • z).im_pos).comp_contMDiffAt
    ((hi (P⁻¹ • z)).of_le (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp))
  exact hh.comp z (hP.of_le (by simp))

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- A true actual deck germ, not a regularity claim about the chosen
half-open angular representative. -/
lemma relativeFactor_upstairs_germ (j : Fin C.atlas.count) (x : ℍ)
    (hx : OrbitSurface.projection C.lift.group x ∈ outerRegion C j) :
    ∃P : SL(2,ℝ),
      (fun z : ℍ => relativeFactor C j (OrbitSurface.projection C.lift.group z)) =ᶠ[𝓝 x]
        (fun z : ℍ => heightRatio ((P⁻¹ • z).im)) := by
  let p := outerCoordinate C j (OrbitSurface.projection C.lift.group x) hx
  have hpos : 0 < p.val.2 := (uniform_height_pos outerCut outerCut_pos).trans p.property.2
  have hproj := outerCoordinate_spec C j (OrbitSurface.projection C.lift.group x) hx
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff C.lift.group _ _).mp hproj
  change (g:SL(2,ℝ)) • (C.atlas.scaling j • Cusps.upperPoint p.val.1 ⟨p.val.2,hpos⟩) = x at hg
  let P : SL(2,ℝ) := (g:SL(2,ℝ))*C.atlas.scaling j
  have hframe : P⁻¹ • x = Cusps.upperPoint p.val.1 ⟨p.val.2,hpos⟩ := by
    calc
      _ = P⁻¹ • (P • Cusps.upperPoint p.val.1 ⟨p.val.2,hpos⟩) := by rw [←hg,mul_smul]
      _ = _ := inv_smul_smul P (Cusps.upperPoint p.val.1 ⟨p.val.2,hpos⟩)
  have hnear : ∀ᶠ z in 𝓝 x, uniformHeight outerCut < (P⁻¹ • z).im := by
    have hcont : Continuous (fun z : ℍ => (P⁻¹ • z).im) :=
      UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)
    have hlt : uniformHeight outerCut < (P⁻¹ • x).im := by
      rw [hframe]
      simpa [Cusps.upperPoint,UpperHalfPlane.im] using p.property.2
    exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hlt)
  refine ⟨P,?_⟩
  filter_upwards [hnear] with z hz
  let w : ℍ := P⁻¹ • z
  have hpoint : Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩ = w := by
    apply UpperHalfPlane.ext
    exact Complex.re_add_im (w:ℂ)
  have hez : z = (g:SL(2,ℝ)) • (C.atlas.scaling j • Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩) := by
    rw [hpoint,←mul_smul]
    exact (smul_inv_smul P z).symm
  have hprojz : OrbitSurface.projection C.lift.group z = heightPoint C j w.re ⟨w.im,w.im_pos⟩ := by
    calc
      _ = OrbitSurface.projection C.lift.group ((g:SL(2,ℝ)) •
        (C.atlas.scaling j • Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩)) := congrArg _ hez
      _ = _ := OrbitSurface.projection_smul C.lift.group g _
  rw [hprojz,relativeFactor_heightPoint C j w.re ⟨w.im,w.im_pos⟩ hz]

theorem relativeFactor_upstairs_smooth (j : Fin C.atlas.count) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞)
      (fun z : ℍ => relativeFactor C j (OrbitSurface.projection C.lift.group z)) := by
  intro x
  by_cases hx : OrbitSurface.projection C.lift.group x ∈
      closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))
  · obtain ⟨P,hgerm⟩ := relativeFactor_upstairs_germ C j x (closed_inner_subset_outer C j hx)
    exact (heightRatio_frame_smooth P x).congr_of_eventuallyEq hgerm
  · have h := relativeFactor_eventually_one_off_inner C j _ hx
    have hgerm : (fun z : ℍ => relativeFactor C j (OrbitSurface.projection C.lift.group z)) =ᶠ[𝓝 x]
        (fun _ => (1:ℝ)) := (OrbitSurface.continuous_projection C.lift.group).continuousAt.eventually h
    exact contMDiffAt_const.congr_of_eventuallyEq hgerm

/-- Genuine REAL C-infinity on the original quotient and all original
horocycles. No new smoothness law is inserted into the source data. -/
theorem relativeFactor_smooth (j : Fin C.atlas.count) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (relativeFactor C j) := by
  intro q
  obtain ⟨a,ha⟩ := OrbitSurface.projection_surjective C.lift.group q
  let l := OrbitSurface.localInverse C.lift.group a
  have hq : q ∈ l.source := by
    rw [←ha]
    exact (OrbitSurface.projection_isCoveringMap C.lift.group).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hl := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse C.lift.group a hq)).of_le
    (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
  have hs := (relativeFactor_upstairs_smooth C j (l q)).comp q hl
  apply hs.congr_of_eventuallyEq
  filter_upwards [l.open_source.mem_nhds hq] with z hz
  have he : OrbitSurface.projection C.lift.group (l z) = z := by
    simpa only [l,OrbitSurface.localInverse_symm] using l.left_inv hz
  simp only [Function.comp_apply,he]

lemma relativeFactor_continuous (j : Fin C.atlas.count) : Continuous (relativeFactor C j) :=
  (relativeFactor_smooth C j).continuous
end WP.V5.Spectral.CuspRelative
