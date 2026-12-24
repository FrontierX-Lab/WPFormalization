import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Stage1.MarkedQuotientTransport

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "L2" => ActualPDE.L2Space l.group
local notation "Core" => compactCoreGraph l.group

theorem continuous_of_native_smooth (u : Q → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group u) ActualPDE.upperHalfPlaneSet) :
    Continuous u := by
  apply (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_iff l.group u).mpr
  have h := hu.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  convert h using 1
  funext z
  simp [ActualPDE.zeroExtendedLift, z.im_pos]

theorem bounded_of_continuous_compact (u : Q → ℂ) (hc : Continuous u)
    (hu : HasCompactSupport u) : ∃ M : ℝ, ∀ z, ‖u z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hu.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, fun z => ?_⟩
  by_cases hz : z ∈ tsupport u
  · exact (hM z hz).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hz]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Filter
open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Strong time continuity for a contraction family follows from continuity
on a norm-dense set. This applies to the compact differential core. -/
theorem continuous_contractions_of_dense (T : ℝ → E →L[ℂ] F) {A : Set E} (hA : Dense A)
    (hT : ∀ t v, ‖T t v‖ ≤ ‖v‖) (hCont : ∀ v ∈ A, Continuous (fun t => T t v))
    (v : E) : Continuous (fun t => T t v) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨u, hu, hNear⟩ := (Metric.mem_closure_iff.mp (hA v)) (ε / 4) (by positivity)
  have hV : ‖v - u‖ < ε / 4 := by simpa only [dist_eq_norm] using hNear
  obtain ⟨δ, hδ, hSmall⟩ := Metric.continuousAt_iff.mp (hCont u hu).continuousAt
    (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hM : ‖T t u - T t₀ u‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hSmall ht
  have hLeft : ‖T t v - T t u‖ < ε / 4 := by
    rw [← map_sub]
    exact (hT t (v - u)).trans_lt hV
  have hRight : ‖T t₀ u - T t₀ v‖ < ε / 4 := by
    rw [norm_sub_rev, ← map_sub]
    exact (hT t₀ (v - u)).trans_lt hV
  have hSplit : T t v - T t₀ v =
      (T t v - T t u) + ((T t u - T t₀ u) + (T t₀ u - T t₀ v)) := by abel
  rw [dist_eq_norm, hSplit]
  refine (norm_add_le _ _).trans_lt ?_
  have hSum := norm_add_le (T t u - T t₀ u) (T t₀ u - T t₀ v)
  linarith only [hSum, hLeft, hM, hRight]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups InnerProductSpace _root_.Topology
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) [IsFiniteMeasure (frameMeasure Γ)]

set_option maxHeartbeats 500000 in
/-- The actual geodesic flow has a continuous L² orbit for bounded
continuous representatives of functions on its actual point quotient. -/
theorem actualFrameFlow_continuous_pointLift (f : OrbitSurface Γ → ℂ) (hCont : Continuous f)
    (hf : MemLp f 2 (area Γ)) (b : ℝ) (hBound : ∀ p, ‖f p‖ ≤ b) :
    Continuous (fun t => actualFrameFlowL2 Γ t (actualFrameLiftL2 Γ (hf.toLp f))) := by
  let v := hf.toLp f
  let J := actualFrameLiftL2 Γ
  let x (t : ℝ) := actualFrameFlowL2 Γ t (J v)
  let F (t : ℝ) (q : FrameBundle Γ) := f (frameBase Γ (nativeGeodesicFlow Γ t q))
  have hJ : ⇑(J v) =ᵐ[frameMeasure Γ] f ∘ frameBase Γ :=
    (Lp.coeFn_compMeasurePreserving v (frameBase_measurePreserving Γ)).trans
      ((frameBase_measurePreserving Γ).quasiMeasurePreserving.ae hf.coeFn_toLp)
  have hRep (t : ℝ) : ⇑(x t) =ᵐ[frameMeasure Γ] F t :=
    (Lp.coeFn_compMeasurePreserving (J v) (actualFrameFlow_preserving Γ t)).trans
      ((actualFrameFlow_preserving Γ t).quasiMeasurePreserving.ae hJ)
  have hX (t : ℝ) : ‖x t‖ = ‖v‖ :=
    ((actualFrameFlowL2 Γ t).norm_map _).trans (J.norm_map _)
  have hJoint : Continuous (fun p : ℝ × FrameBundle Γ => F p.1 p.2) :=
    hCont.comp ((continuous_frameBase Γ).comp (native_geodesicFlow_continuous Γ))
  have hF (t : ℝ) : Continuous (F t) := by
    change Continuous ((fun p : ℝ × FrameBundle Γ => F p.1 p.2) ∘ fun q : FrameBundle Γ => (t, q))
    exact hJoint.comp (continuous_const.prodMk continuous_id)
  have hFt (q : FrameBundle Γ) : Continuous (fun t => F t q) := by
    change Continuous ((fun p : ℝ × FrameBundle Γ => F p.1 p.2) ∘ fun t : ℝ => (t, q))
    exact hJoint.comp (continuous_id.prodMk continuous_const)
  have hb : 0 ≤ b := (norm_nonneg (f (projection Γ UpperHalfPlane.I))).trans (hBound _)
  apply continuous_iff_continuousAt.mpr
  intro t₀
  let K (t : ℝ) (q : FrameBundle Γ) := inner ℂ (F t q) (F t₀ q)
  have hK : Continuous (fun t => ∫ q, K t q ∂frameMeasure Γ) := by
    refine continuous_of_dominated (bound := fun _ => b * b) (fun t => ?_)
      (fun t => ae_of_all _ fun q => ?_) (integrable_const _) (ae_of_all _ fun q => ?_)
    · exact ((hF t).inner (hF t₀)).measurable.aestronglyMeasurable
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hBound _) (hBound _) (norm_nonneg _) hb)
    · exact (hFt q).inner continuous_const
  have hInner (t : ℝ) : inner ℂ (x t) (x t₀) = ∫ q, K t q ∂frameMeasure Γ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRep t, hRep t₀] with q h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂
  have hSq : Continuous (fun t => ‖x t - x t₀‖ ^ 2) := by
    have hEq (t : ℝ) : ‖x t - x t₀‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * (∫ q, K t q ∂frameMeasure Γ).re + ‖v‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hX, hX, hInner]
      rfl
    rw [show (fun t => ‖x t - x t₀‖ ^ 2) = fun t =>
      ‖v‖ ^ 2 - 2 * (∫ q, K t q ∂frameMeasure Γ).re + ‖v‖ ^ 2 from funext hEq]
    change Continuous (((fun _ : ℝ => ‖v‖ ^ 2) -
      (fun _ : ℝ => (2 : ℝ)) * (Complex.re ∘ fun t => ∫ q, K t q ∂frameMeasure Γ)) +
      fun _ : ℝ => ‖v‖ ^ 2)
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hK))).add continuous_const
  have hNorm : Continuous (fun t => ‖x t - x t₀‖) := by
    have hRoot : (fun t => Real.sqrt (‖x t - x t₀‖ ^ 2)) = fun t => ‖x t - x t₀‖ :=
      funext fun _ => Real.sqrt_sq (norm_nonneg _)
    rw [← hRoot]
    exact Real.continuous_sqrt.comp' hSq
  change Tendsto x (𝓝 t₀) (𝓝 (x t₀))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hT : Tendsto (fun t => ‖x t - x t₀‖) (𝓝 t₀) (𝓝 ‖x t₀ - x t₀‖) :=
    hNorm.continuousAt
  simpa only [dist_eq_norm, sub_self, norm_zero] using hT

/-- On the original finite-area frame quotient, the physical spherical
averaging path is strong-continuous on the full original area L². -/
theorem actualSphericalAverage_continuous_of_dense
    (hD : Dense {v : Lp ℂ 2 (area Γ) | ∃ (f : OrbitSurface Γ → ℂ) (hf : MemLp f 2 (area Γ)),
      v = hf.toLp f ∧ Continuous f ∧ ∃ b : ℝ, ∀ p, ‖f p‖ ≤ b})
    (v : Lp ℂ 2 (area Γ)) : Continuous (fun t => actualSphericalAverage Γ t v) := by
  apply continuous_contractions_of_dense (actualSphericalAverage Γ) hD
    (norm_actualSphericalAverage_apply_le Γ) _ v
  rintro _ ⟨f, hf, rfl, hc, b, hb⟩
  exact ((actualFrameLiftL2 Γ).toContinuousLinearMap.adjoint.continuous).comp
    (actualFrameFlow_continuous_pointLift Γ f hc hf b hb)

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.NativeQuotient WP.V5.Spectral.HuangContinuous

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "μ" => ActualPDE.surfaceArea l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "T" => originalNativeSphericalAverage Γ l

@[simp] theorem originalNativeSphericalAverage_zero (v : H) : T 0 v = v := by
  let U := nativeSphericalAreaL2Equiv Γ l
  change U.symm (actualSphericalAverage Γ 0 (U v)) = v
  rw [actualSphericalAverage_zero, ContinuousLinearMap.id_apply, U.symm_apply_apply]

theorem norm_originalNativeSphericalAverage_apply_le (t : ℝ) (v : H) : ‖T t v‖ ≤ ‖v‖ := by
  let U := nativeSphericalAreaL2Equiv Γ l
  change ‖U.symm (actualSphericalAverage Γ t (U v))‖ ≤ ‖v‖
  rw [U.symm.norm_map, ← U.norm_map v]
  exact norm_actualSphericalAverage_apply_le Γ t (U v)

/-- Strong continuity of actual spherical averaging for all vectors in the
original finite-area L², with the original differential core as dense tests. -/
theorem originalNativeSphericalAverage_continuous [IsFiniteMeasure μ] (v : H) :
    Continuous (fun t => T t v) := by
  let e := (liftHomeomorph Γ l).toMeasurableEquiv
  let he : MeasurePreserving e μ (area Γ) :=
    liftForward_measurePreserving Γ l (quotientGeometrySpecification Γ)
  let U := nativeSphericalAreaL2Equiv Γ l
  letI : IsFiniteMeasure (area Γ) := ⟨by
    rw [← he.map_eq, Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ]
    exact measure_lt_top μ univ⟩
  let hp := frameBase_measurePreserving Γ
  letI : IsFiniteMeasure (frameMeasure Γ) := ⟨by
    calc
      (frameMeasure Γ) univ = (frameMeasure Γ) (frameBase Γ ⁻¹' (univ : Set (OrbitSurface Γ))) := by
        rw [preimage_univ]
      _ = (area Γ) univ := hp.measure_preimage MeasurableSet.univ.nullMeasurableSet
      _ < ⊤ := measure_lt_top _ _⟩
  let K := ActualOperator.compactCoreGraph l.group |>.map (LinearMap.fst ℂ H H)
  refine continuous_contractions_of_dense T (ActualOperator.compactCoreGraph_dense l.group)
    (norm_originalNativeSphericalAverage_apply_le Γ l) ?_ v
  intro x hx
  have hx' : x ∈ K := hx
  obtain ⟨p, hpCore, hpFirst⟩ := Submodule.mem_map.mp hx'
  change p.1 = x at hpFirst
  obtain ⟨u, _, hu, _, hc, _, huFirst, _⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group p).mp hpCore
  let g : OrbitSurface Γ → ℂ := u ∘ e.symm
  let hg := hu.2.comp_measurePreserving (he.symm e)
  have hCont := continuous_of_native_smooth Γ l u hu.1
  obtain ⟨b, hb⟩ := bounded_of_continuous_compact Γ l u hCont hc
  have hL : U x = hg.toLp g := by
    rw [← hpFirst, ← huFirst]
    exact measuredL2Equiv_toLp e he u hu.2
  have hG := (hCont.comp (liftHomeomorph Γ l).symm.continuous)
  have hFlow := actualFrameFlow_continuous_pointLift Γ g hG hg b (fun p => hb (e.symm p))
  change Continuous (fun t => U.symm ((actualFrameLiftL2 Γ).toContinuousLinearMap.adjoint
    (actualFrameFlowL2 Γ t (actualFrameLiftL2 Γ (U x)))))
  rw [hL]
  exact U.symm.continuous.comp (((actualFrameLiftL2 Γ).toContinuousLinearMap.adjoint.continuous).comp hFlow)

end WP.V5.AmbientSpectral
