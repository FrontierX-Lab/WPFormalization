import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.L2CompactParameterContinuity
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalContinuity
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalSupport

/-! Strong continuity of the original spherical averages with
locally finite hyperbolic area, including infinite-area slices. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped UpperHalfPlane MatrixGroups ContDiff InnerProductSpace Topology ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.NativeQuotient WP.V5.AmbientSpectral WP.V5.Task2.CriticalMoving.Joint

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "A" => originalNativeAngularMean Γ l
local notation "S" => originalNativeSphericalAverage Γ l

private theorem original_angular_means_uniform_support (u : Q → ℂ)
    (hu : HasCompactSupport u) (T : ℝ) :
    ∃ K : Set Q, IsCompact K ∧ ∀ t : ℝ, |t| ≤ T → ∀ q ∉ K, A t u q = 0 := by
  let e := liftHomeomorph Γ l
  let v : OrbitSurface Γ → ℂ := u ∘ e.symm
  have hSupport : Function.support v = e '' Function.support u := by
    ext q
    constructor
    · intro hq
      exact ⟨e.symm q, hq, e.apply_symm_apply q⟩
    · rintro ⟨p, hp, rfl⟩
      simpa only [v,Function.mem_support,Function.comp_apply,e.symm_apply_apply] using hp
  have hv : HasCompactSupport v := by
    rw [HasCompactSupport, tsupport, hSupport, ← e.image_closure]
    exact hu.image e.continuous
  letI := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  letI : ProperSpace (OrbitSurface Γ) := quotientClassicalGeometry.proper Γ
  let o := root Γ
  have hTop := WP.V5.Local.Statements.quotient_native_topology Γ (quotientGeometrySpecification Γ)
  have hvMetric := (congrArg (fun top => @HasCompactSupport (OrbitSurface Γ) ℂ top _ v) hTop).mpr hv
  obtain ⟨R,hR⟩ := hvMetric.isBounded.subset_closedBall o
  have hROld := (congrArg (fun top => @tsupport (OrbitSurface Γ) ℂ _ top v ⊆ closedBall o R) hTop).mp hR
  let C := closedBall o (R + T)
  have hCOld := (congrArg (fun top => @IsCompact (OrbitSurface Γ) top C) hTop).mp
    (isCompact_closedBall o (R + T))
  refine ⟨e.symm '' C, hCOld.image e.symm.continuous,fun t ht q hq => ?_⟩
  have hSubset := rawAngularMean_tsupport_subset_closedBall Γ v t T R ht o hROld
  have hNot : e q ∉ tsupport (rawAngularMean Γ v t) := by
    intro h
    exact hq ⟨e q,hSubset h,e.symm_apply_apply q⟩
  change rawAngularMean Γ v t (e q) = 0
  exact image_eq_zero_of_notMem_tsupport hNot

private theorem original_angular_mean_slice_continuity (u : Q → ℂ) (hu : Continuous u)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) (t : ℝ) :
    Continuous (A t u) := by
  change Continuous ((fun p : ℝ × Q => A p.1 u p.2) ∘ (fun q : Q => (t,q)))
  exact (originalNativeAngularMean_continuous_joint Γ l u hu M hM).comp
    (continuous_const.prodMk continuous_id)

private theorem original_angular_mean_time_continuity (u : Q → ℂ) (hu : Continuous u)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) (q : Q) :
    Continuous (fun t : ℝ => A t u q) := by
  change Continuous ((fun p : ℝ × Q => A p.1 u p.2) ∘ (fun t : ℝ => (t,q)))
  exact (originalNativeAngularMean_continuous_joint Γ l u hu M hM).comp
    (continuous_id.prodMk continuous_const)

private theorem original_angular_mean_bound_all (u : Q → ℂ) (M : ℝ)
    (hM : ∀ q, ‖u q‖ ≤ M) (t : ℝ) (q : Q) : ‖A t u q‖ ≤ M := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
  rw [originalNativeAngularMean_projection]
  simpa using norm_integral_le_of_norm_le_const (μ := rotationAngleLaw)
    (Filter.Eventually.of_forall (fun θ => hM
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (modelFrame (z, θ) •
        WP.Geometry.HyperbolicModel.Axial.axis t))))

private theorem original_angular_mean_ae_spherical (u : Q → ℂ) (hu : Continuous u)
    (hcu : HasCompactSupport u) (hU : MemLp u 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) (t : ℝ) :
    ⇑(S t (hU.toLp u)) =ᵐ[qArea] A t u := by
  have hF := original_angular_mean_slice_continuity Γ l u hu M hM t
  have hC := originalNativeAngularMean_hasCompactSupport Γ l t u hcu
  have hA : MemLp (A t u) 2 qArea := hF.memLp_of_hasCompactSupport hC
  have hS : S t (hU.toLp u) = hA.toLp (A t u) :=
    originalNativeSphericalAverage_toLp Γ l t u hu M hM hU hA
  rw [hS]
  exact hA.coeFn_toLp

set_option maxHeartbeats 350000 in
private theorem continuous_original_spherical_on_compact (u : Q → ℂ)
    (hu : Continuous u) (hcu : HasCompactSupport u) (hU : MemLp u 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    Continuous (fun t : ℝ => S t (hU.toLp u)) := by
  let x (t : ℝ) : H := S t (hU.toLp u)
  let F (t : ℝ) (q : Q) := A t u q
  have hFMeas (t : ℝ) : AEStronglyMeasurable (F t) qArea :=
    (original_angular_mean_slice_continuity Γ l u hu M hM t).aestronglyMeasurable
  apply continuous_iff_continuousAt.mpr
  intro t₀
  let T := |t₀| + 1
  obtain ⟨K,hK,hKSupport⟩ := original_angular_means_uniform_support Γ l u hcu T
  have hOpen : IsOpen {t : ℝ | |t| < T} := isOpen_lt continuous_abs continuous_const
  have hT₀ : |t₀| < T := by dsimp [T]; linarith
  have hTimeNear : ∀ᶠ t in 𝓝 t₀, |t| < T := hOpen.mem_nhds hT₀
  have hKNear : ∀ᶠ t in 𝓝 t₀, ∀ q ∉ K, F t q = 0 :=
    hTimeNear.mono (fun t (ht : |t| < T) => hKSupport t ht.le)
  have hFinite : qArea K ≠ (⊤ : ℝ≥0∞) := hK.measure_lt_top.ne
  have hC : ContinuousAt x t₀ :=
    continuousAt_L2_of_compact_dominated x F
      (original_angular_mean_ae_spherical Γ l u hu hcu hU M hM) hFMeas
      (fun q => (original_angular_mean_time_continuity Γ l u hu M hM q).continuousAt)
      M (original_angular_mean_bound_all Γ l u M hM) hK.measurableSet hFinite hKNear
      (hKSupport t₀ hT₀.le)
  exact hC

/-- Strong continuity of the actual spherical operators on original
area L², with no finiteness requirement on that area. -/
theorem original_native_spherical_continuous (v : H) :
    Continuous (fun t : ℝ => S t v) := by
  let K := ActualOperator.compactCoreGraph l.group |>.map (LinearMap.fst ℂ H H)
  refine continuous_contractions_of_dense S (ActualOperator.compactCoreGraph_dense l.group)
    (norm_originalNativeSphericalAverage_apply_le Γ l) ?_ v
  intro x hx
  have hx' : x ∈ K := hx
  obtain ⟨p,hpCore,hpFirst⟩ := Submodule.mem_map.mp hx'
  change p.1 = x at hpFirst
  obtain ⟨u,_,hu,_,hc,_,huFirst,_⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group p).mp hpCore
  have hCont := continuous_of_native_smooth Γ l u hu.1
  obtain ⟨M,hM⟩ := bounded_of_continuous_compact Γ l u hCont hc
  rw [← hpFirst,← huFirst]
  exact continuous_original_spherical_on_compact Γ l u hCont hc hu.2 M hM

end WP.V5.Spectral.SchulzeExact
