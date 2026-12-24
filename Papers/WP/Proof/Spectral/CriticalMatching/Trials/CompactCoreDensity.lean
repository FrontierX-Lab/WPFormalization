import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Density on the original quotient area space. The approximation preserves
compact support and the descended Laplacian gives actual core graph pairs. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.MarkedQuotientTransport

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem contDiffOn_lift_of_smooth {u : ActualPDE.Surface Γ → ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hupper := (real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiffAt_ofComplex hz')).of_le
    (show (⊤ : ℕ∞) ≤ (ω : ℕ∞ω) by simp)
  have hproj := (real_contMDiffAt_of_complex
    (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex z))).of_le
    (show (⊤ : ℕ∞) ≤ (ω : ℕ∞ω) by simp)
  have h := ((hu _).comp z (hproj.comp z hupper)).contDiffAt
  have he : (fun w => u (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 z]
      ActualPDE.zeroExtendedLift Γ u := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz'] with w hw
    have hw' : 0 < w.im := hw
    simp only [ActualPDE.zeroExtendedLift, dite_eq_left hw', UpperHalfPlane.ofComplex_apply_of_im_pos hw']
  exact (h.congr_of_eventuallyEq he.symm).contDiffWithinAt

private theorem smooth_compact_mem_domain {u : ActualPDE.Surface Γ → ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hm : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    hm.toLp u ∈ (compactCoreGraph Γ).map (LinearMap.fst ℂ (H Γ) (H Γ)) := by
  have hd := contDiffOn_lift_of_smooth Γ hu
  obtain ⟨v, _, _, hv, hEq⟩ := exists_actual_compact_laplacian Γ u hd hc
  exact ⟨(hm.toLp u, hv.toLp v), Submodule.subset_span
    ⟨u, v, ⟨hd, hm⟩, hv, hc, hEq, rfl, rfl⟩, rfl⟩

private theorem approximate_continuous_by_same_support_smooth
    (μ : Measure (ActualPDE.Surface Γ)) [IsFiniteMeasureOnCompacts μ]
    {f : ActualPDE.Surface Γ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ActualPDE.Surface Γ → ℂ) (hg : MemLp g 2 μ),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        tsupport g ⊆ tsupport f ∧ dist (hm.toLp f) (hg.toLp g) < ε := by
  let K := tsupport f
  let mass := (μ K) ^ (1 / ((2 : ℝ≥0∞).toReal))
  have hmK : mass ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hc.measure_lt_top.ne
  let δ : ℝ := ε / (2 * (mass.toReal + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hclose, hs⟩ := hf.exists_contMDiff_approx 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
    (continuous_const (y := δ)) (fun _ => hδ)
  have hgC : HasCompactSupport (g : ActualPDE.Surface Γ → ℂ) := hc.mono' (hs.trans subset_closure)
  have hgM : MemLp (g : ActualPDE.Surface Γ → ℂ) 2 μ :=
    g.property.continuous.memLp_of_hasCompactSupport hgC
  refine ⟨g, hgM, g.property, hgC, closure_mono hs, ?_⟩
  have hle : eLpNorm (f - (g : ActualPDE.Surface Γ → ℂ)) 2 μ ≤ ENNReal.ofReal δ * mass := by
    calc
      _ ≤ eLpNorm (K.indicator fun _ => δ) 2 μ := by
        refine eLpNorm_mono (hm.sub hgM).aestronglyMeasurable (fun x => ?_)
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, Real.norm_of_nonneg hδ.le]
          simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm] using (hclose x).le
        · have hfx := image_eq_zero_of_notMem_tsupport hx
          have hgx : g x = 0 := by
            by_contra hgx
            exact hx (subset_closure (hs hgx))
          rw [indicator_of_notMem hx, Pi.sub_apply, hfx, hgx, sub_zero, norm_zero, norm_zero]
      _ ≤ _ := by
        simpa only [mass, Real.enorm_eq_ofReal_abs, abs_of_nonneg hδ.le]
          using eLpNorm_indicator_const_le δ (2 : ℝ≥0∞) hc.isClosed.measurableSet.nullMeasurableSet
  rw [Lp.dist_edist, Lp.edist_toLp_toLp]
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmK) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at hbound
  refine hbound.trans_lt ?_
  have hmpos := ENNReal.toReal_nonneg (a := mass)
  have hdenom : 0 < 2 * (mass.toReal + 1) := by positivity
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
  nlinarith

/-- On the original real atlas a compact continuous function can be
approximated in the original area L² norm by functions in the genuine core. -/
private theorem approximate_continuous_by_core {f : ActualPDE.Surface Γ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 (ActualPDE.surfaceArea Γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ (compactCoreGraph Γ).map (LinearMap.fst ℂ (H Γ) (H Γ)),
      dist (hm.toLp f) g < ε := by
  obtain ⟨g,hg,hs,hgc,_,hd⟩ := approximate_continuous_by_same_support_smooth Γ
    (ActualPDE.surfaceArea Γ) hf hc hm hε
  exact ⟨hg.toLp g, smooth_compact_mem_domain Γ hs hgc hg, hd⟩

/-- The actual graph domain of the original compact-core Laplace
expression is dense in the original quotient L² space. -/
theorem compactCoreGraph_dense_proved :
    Dense ((compactCoreGraph Γ).map (LinearMap.fst ℂ (H Γ) (H Γ)) : Set (H Γ)) := by
  intro f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hf := Lp.memLp f
  obtain ⟨h, hh, hdist, hcont, hm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  have hnorm : dist f (hm.toLp h) ≤ ε / 2 := by
    conv_lhs => rw [← Lp.toLp_coeFn f hf]
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  obtain ⟨g, hg, hd⟩ := approximate_continuous_by_core Γ hcont hh hm (half_pos hε)
  exact ⟨g, hg, (dist_triangle f _ g).trans_lt (by linarith)⟩

/-- A compactly supported cutoff on the same quotient, equal to one on a
prescribed closed ball. Its literal lift is smooth in the upper half-plane. -/
theorem exists_actual_compact_ball_cutoff (x : ActualPDE.Surface Γ) (R : ℝ) :
    ∃ χ : ActualPDE.Surface Γ → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ χ) ActualPDE.upperHalfPlaneSet ∧
      Continuous χ ∧ HasCompactSupport χ ∧ EqOn χ 1 (Metric.closedBall x R) := by
  let s := (Metric.ball x (R + 1))ᶜ
  let t := Metric.closedBall x R
  have hs : IsClosed s := Metric.isOpen_ball.isClosed_compl
  have ht : IsClosed t := Metric.isClosed_closedBall
  have hd : Disjoint s t :=
    disjoint_left.mpr fun _ hs' ht' => hs' (Metric.closedBall_subset_ball (by linarith) ht')
  obtain ⟨η,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞)) hs ht hd
  let χ : ActualPDE.Surface Γ → ℂ := fun q => ((η q : ℝ) : ℂ)
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) χ :=
    Complex.ofRealCLM.contDiff.contMDiff.comp η.contMDiff
  refine ⟨χ,contDiffOn_lift_of_smooth Γ hc,hc.continuous,?_ ,?_⟩
  · apply (isCompact_closedBall x (R+1)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro q hq
    by_contra h
    apply hq
    have hz : q ∈ s := fun hh => h (Metric.ball_subset_closedBall hh)
    change (η q : ℂ) = 0
    rw [hzero hz]
    simp
  · intro q hq
    change (η q : ℂ) = 1
    rw [hone hq]
    simp

/-- Smooth tests compactly supported strictly inside the actual open
surface domain are dense in its own restricted-area complex L² space.
Their ambient zero extensions are smooth and square integrable as well. -/
theorem compactInteriorTests_dense (U : Set (ActualPDE.Surface Γ)) (hU : IsOpen U) :
    Dense {v : Lp ℂ 2 ((ActualPDE.surfaceArea Γ).restrict U) |
      ∃ (g : ActualPDE.Surface Γ → ℂ) (hg : MemLp g 2 ((ActualPDE.surfaceArea Γ).restrict U)),
        hg.toLp g = v ∧ ActualPDE.IsSmoothSquareIntegrable Γ g ∧
          HasCompactSupport g ∧ tsupport g ⊆ U} := by
  let area := ActualPDE.surfaceArea Γ
  let μ := area.restrict U
  let ν := area.comap (Subtype.val : U → ActualPDE.Surface Γ)
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : ν.Regular := Measure.Regular.comap' area hU.isOpenEmbedding_subtypeVal
  have hMP : MeasurePreserving (Subtype.val : U → ActualPDE.Surface Γ) ν μ :=
    measurePreserving_subtype_coe hU.measurableSet
  intro f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hf := Lp.memLp f
  have hfU := hf.comp_measurePreserving hMP
  obtain ⟨s,hsC,hsNear,hsCont,_hsL2⟩ := hfU.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  let g : ActualPDE.Surface Γ → ℂ := Function.extend Subtype.val s 0
  have hgC : HasCompactSupport g := hsC.extend_zero continuous_subtype_val
  have hgCont : Continuous g := HasCompactSupport.continuous_extend_zero hU hsCont hsC
  have hgSub : tsupport g ⊆ U :=
    (hsC.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)
  have hg : MemLp g 2 μ := hgCont.memLp_of_hasCompactSupport hgC
  have hEq : g ∘ (Subtype.val : U → ActualPDE.Surface Γ) = s :=
    Function.extend_comp Subtype.val_injective _ _
  have heLp : eLpNorm ((f : ActualPDE.Surface Γ → ℂ) - g) 2 μ ≤ ENNReal.ofReal (ε/2) := by
    rw [← eLpNorm_comp_measurePreserving (hf.sub hg).aestronglyMeasurable hMP]
    have hComp : ((f : ActualPDE.Surface Γ → ℂ) - g) ∘ (Subtype.val : U → ActualPDE.Surface Γ) =
        (f : ActualPDE.Surface Γ → ℂ) ∘ (Subtype.val : U → ActualPDE.Surface Γ) - s := by
      funext x
      exact congrArg (fun a => f x - a) (congrFun hEq x)
    rwa [hComp]
  have hNear : dist f (hg.toLp g) ≤ ε/2 := by
    conv_lhs => rw [← Lp.toLp_coeFn f hf]
    rw [Lp.dist_edist,Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  obtain ⟨u,hu,huSmooth,huCompact,huSupp,huNear⟩ :=
    approximate_continuous_by_same_support_smooth Γ μ hgCont hgC hg (half_pos hε)
  have huAmbient : MemLp u 2 area := huSmooth.continuous.memLp_of_hasCompactSupport huCompact
  refine ⟨hu.toLp u, ⟨u, hu, rfl, ⟨contDiffOn_lift_of_smooth Γ huSmooth, huAmbient⟩,
    huCompact, huSupp.trans hgSub⟩, ?_⟩
  exact (dist_triangle f _ _).trans_lt (by linarith)

end WP.V5.Task2.CriticalMoving.ActualOperator
