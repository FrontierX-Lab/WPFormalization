import Papers.WP.Proof.Geometry.ActualCoreAtlasBoundary
import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- Scalar restriction in the SAME complex charts, without replacing the atlas. -/
theorem real_contMDiffAt_of_complex {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] {f : M → N} {p : M}
    (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω f p := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

/-- The actual upper-plane point for a normal-first coordinate, at arbitrary real t. -/
def ambientCuspUpper (ell : ℝ) (v : ℝ × ℝ) : ℍ :=
  ⟨⟨v.2, Real.exp (ell - v.1)⟩, Real.exp_pos _⟩

@[simp] theorem ambientCuspUpper_re (ell : ℝ) (v : ℝ × ℝ) :
    (ambientCuspUpper ell v).re = v.2 := rfl

@[simp] theorem ambientCuspUpper_im (ell : ℝ) (v : ℝ × ℝ) :
    (ambientCuspUpper ell v).im = Real.exp (ell - v.1) := rfl

/-- This real-analytic formula is defined on BOTH sides of t=0. -/
theorem ambientCuspUpper_realAnalytic (ell : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ω (ambientCuspUpper ell) := by
  have hc : ContDiff ℝ ω (fun v : ℝ × ℝ => (ambientCuspUpper ell v : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_snd.prodMk (Real.contDiff_exp.comp (contDiff_const.sub contDiff_fst)))
  intro v
  have hupper := real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiffAt_ofComplex (ambientCuspUpper ell v).im_pos)
  convert hupper.comp v hc.contMDiff.contMDiffAt using 1
  funext w
  exact (UpperHalfPlane.ofComplex_apply (ambientCuspUpper ell w)).symm

/-- The actual normal/physical-horizontal forward coordinates upstairs. -/
def ambientCuspForward (P : SL(2, ℝ)) (ell : ℝ) (z : ℍ) : ℝ × ℝ :=
  (ell - Real.log (P⁻¹ • z).im, (P⁻¹ • z).re)

@[simp] theorem ambientCuspForward_frame_upper (P : SL(2, ℝ)) (ell : ℝ) (v : ℝ × ℝ) :
    ambientCuspForward P ell (P • ambientCuspUpper ell v) = v := by
  simp [ambientCuspForward, Real.log_exp]

theorem ambientCuspFrame_forward (P : SL(2, ℝ)) (ell : ℝ) (z : ℍ) :
    P • ambientCuspUpper ell (ambientCuspForward P ell z) = z := by
  have hh : ambientCuspUpper ell (ambientCuspForward P ell z) = P⁻¹ • z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simp [ambientCuspForward]
    · simp [ambientCuspForward, Real.exp_log (P⁻¹ • z).im_pos]
  rw [hh, smul_inv_smul]

/-- The frame part is analytic in the already installed actual upper-plane charts. -/
theorem ambientCuspFrame_realAnalytic (P : SL(2, ℝ)) (ell : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ω (fun v => P • ambientCuspUpper ell v) := by
  intro v
  exact (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) _)).comp v
      (ambientCuspUpper_realAnalytic ell v)

/-- The original ambient quotient map, not a newly supplied realization. -/
def actualAmbientCuspMap (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (ell : ℝ) :
    ℝ × ℝ → OrbitSurface Γ := fun v => OrbitSurface.projection Γ (P • ambientCuspUpper ell v)

theorem actualAmbientCuspMap_realAnalytic (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (P : SL(2, ℝ)) (ell : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ω (actualAmbientCuspMap Γ P ell) := by
  intro v
  exact (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ _)).comp v
    (ambientCuspFrame_realAnalytic P ell v)

/-- Pointwise identification with the already proved original signed cylinder map. -/
theorem actualAmbientCuspMap_eq_cylinder (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (ell : ℝ) (v : ℝ × ℝ) :
    actualAmbientCuspMap Γ P ell v =
      actualCylinderInclusion Γ γ P q hform ((v.2 : AddCircle q), ell - v.1) := by
  let z := P • ambientCuspUpper ell v
  have hcoord : parabolicQuotientHomeomorph P γ q hform
      (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z) =
        ((v.2 : AddCircle q), ell - v.1) := by
    change (((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2) = _
    simp [z, cuspCoordinates, horizontalCoordinates, Real.log_exp]
  change cuspInclusion Γ γ (OrbitSurface.projection _ z) =
    cuspInclusion Γ γ ((parabolicQuotientHomeomorph P γ q hform).symm _)
  rw [← hcoord, Homeomorph.symm_apply_apply]

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- The actual logarithmic forward coordinates are real analytic throughout the plane. -/
theorem ambientCuspForward_realAnalytic (P : SL(2, ℝ)) (ell : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ω (ambientCuspForward P ell) := by
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω ((↑) : ℍ → ℂ) :=
    fun z => real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)
  have hr := Complex.reCLM.contMDiff.comp hcoe
  have hi := Complex.imCLM.contMDiff.comp hcoe
  have hl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ω (fun z : ℍ => Real.log z.im) :=
    fun z => (Real.contDiffAt_log.mpr z.im_ne_zero).comp_contMDiffAt (hi z)
  have hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ω
      (fun z : ℍ => (ell - Real.log z.im, z.re)) :=
    (contMDiff_const.sub hl).prodMk_space hr
  intro z
  exact (hb (P⁻¹ • z)).comp z (real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) z))

/-- Forward coordinates through the actual chosen covering local inverse. -/
def actualAmbientCuspLocalForward (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (a : ℍ) (P : SL(2, ℝ)) (ell : ℝ) : OrbitSurface Γ → ℝ × ℝ :=
  ambientCuspForward P ell ∘ OrbitSurface.localInverse Γ a

theorem actualAmbientCuspLocalForward_realAnalytic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a : ℍ) (P : SL(2, ℝ)) (ell : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ω (actualAmbientCuspLocalForward Γ a P ell)
      (OrbitSurface.localInverse Γ a).source := by
  intro p hp
  exact ((ambientCuspForward_realAnalytic P ell _).comp p
    (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hp))).contMDiffWithinAt

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

theorem actualAmbientCuspMap_eq_coreCollar (t x : ℝ)
    (ht : t ∈ Ico (0 : ℝ) (actualInwardCuspWidth q δ)) :
    actualAmbientCuspMap Γ P (cuspCutHeight q δ) (t, x) =
      (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
        ((x : AddCircle q), ⟨t, ht⟩)).val := by
  rw [actualAmbientCuspMap_eq_cylinder Γ γ P q hform,
    actualCoreInwardCuspCollar_coe]

include hγ hform hq hδ hsmall in
/-- This is a true ambient extension, including negative t, above the same quarter cut. -/
theorem actualAmbientCuspMap_mem_quarter (t x : ℝ) (ht : t < actualInwardCuspWidth q δ) :
    actualAmbientCuspMap Γ P (cuspCutHeight q δ) (t, x) ∈ cuspRegion Γ (1 / 4) γ := by
  have hh : cuspCutHeight q (1 / 4) < cuspCutHeight q δ - t :=
    (actualInwardCuspWidth_lower q hq δ hδ hsmall).trans (sub_lt_sub_left ht _)
  rw [actualAmbientCuspMap_eq_cylinder Γ γ P q hform]
  exact (actualCylinderInclusion_mem_cuspRegion_iff Γ γ hγ P q hform hq
    (1 / 4) (by norm_num) (by norm_num) _ hh).mpr hh

include hγ hform hq hδ hsmall in
/-- The actual core cuts the genuine two-sided ambient band by t≥0, without a clamp. -/
theorem actualAmbientCuspMap_mem_core_iff (t x : ℝ)
    (ht : t < actualInwardCuspWidth q δ) :
    actualAmbientCuspMap Γ P (cuspCutHeight q δ) (t, x) ∈ deepParabolicTruncation Γ δ ↔
      0 ≤ t := by
  have hh : cuspCutHeight q (1 / 4) < cuspCutHeight q δ - t :=
    (actualInwardCuspWidth_lower q hq δ hδ hsmall).trans (sub_lt_sub_left ht _)
  rw [actualAmbientCuspMap_eq_cylinder Γ γ P q hform,
    actualCylinderInclusion_mem_core_iff Γ γ hγ P q hform hq δ hδ hsmall _ hh]
  constructor <;> intro h <;> linarith

end WP.Geometry.HyperbolicCusps
