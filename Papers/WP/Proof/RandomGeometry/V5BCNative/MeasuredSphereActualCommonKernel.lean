import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource

/-! The actual area-time resampler on the original quotient, with the
uniform time and the matched leaf time on the same physical draw. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Set MeasureTheory ProbabilityTheory
open scoped Topology unitInterval UpperHalfPlane MatrixGroups ENNReal ProbabilityTheory

namespace WP.V5.Brownian

open WP.V5.Stage1 WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel
open WP.V5.Brownian.Classical.ConditionalTransport

/-- Matching the nearest-leaf time preserves the original upstairs
Dirichlet sample. -/
theorem fullAreaLeafTime_quantile_upstairs_marginal
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    let ρ := fullAreaLeafTimeKernel Γ hΓ times contourTime
    ∀ (R : Kernel Ω (I × ℍ)),
      (∀ ω, (R ω).map (fun p => (quantile ρ.fst ω p.1,p.2)) = ρ ω) →
      ∀ ω, (R ω).map Prod.snd = fullAreaUpstairsKernel (Γ ω) := by
  intro ρ R hT ω
  let _ : IsMarkovKernel ρ := fullAreaLeafTimeKernel_isMarkov Γ hΓ times hTimes contourTime hContour
  let quantU (p : I × ℍ) := (quantile ρ.fst ω p.1,p.2)
  have hQuantU : Measurable quantU :=
    ((measurable_quantile ρ.fst).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have hPush := congrArg (Measure.map (Prod.snd : I × ℍ → ℍ)) (hT ω)
  change ((R ω).map quantU).map Prod.snd = (ρ ω).map Prod.snd at hPush
  rw [Measure.map_map measurable_snd hQuantU] at hPush
  change (R ω).map Prod.snd = (ρ ω).map Prod.snd at hPush
  rw [hPush]
  have hTime : Measurable (fun x : ℍ => nearestLeafTime (times ω) (contourTime (ω,x))) :=
    measurable_nearestLeafTime (fun _ : ℍ => times ω) (fun x => contourTime (ω,x))
      (fun _ => measurable_const) (hContour.comp measurable_prodMk_left)
  have hChoice : Measurable (fun x : ℍ =>
      (nearestLeafTime (times ω) (contourTime (ω,x)),x)) := hTime.prodMk measurable_id
  rw [show ρ ω = (fullAreaUpstairsKernel (Γ ω)).map
    (fun x => (nearestLeafTime (times ω) (contourTime (ω,x)),x)) from
      fullAreaLeafTimeKernel_apply Γ hΓ times hTimes contourTime hContour ω,
    Measure.map_map measurable_snd hChoice]
  exact Measure.map_id

/-- An actual quantile sampler with its uniform and matched-time identities
has the literal physical marginal on the same original quotient. -/
theorem fullAreaLeafTime_quantile_orbit_marginals
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (l : ∀ ω, SL2Lift (Deck (Γ ω).val))
    [∀ ω, DiscreteTopology (l ω).group] [∀ ω, IsCancelSMul (l ω).group ℍ]
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    let ρ := fullAreaLeafTimeKernel Γ hΓ times contourTime
    ∀ (R : Kernel Ω (I × ℍ)),
      R.fst = Kernel.const Ω (volume : Measure I) →
      (∀ ω, (R ω).map (fun p => (quantile ρ.fst ω p.1,p.2)) = ρ ω) →
      ∀ ω, let π := OrbitSurface.projection (l ω).group
        let lift (p : I × ℍ) := (p.1,π p.2)
        let μ := (R ω).map lift
        μ.map Prod.fst = (volume : Measure I) ∧
        μ.map Prod.snd = (OrbitSurface.area (l ω).group univ)⁻¹ • OrbitSurface.area (l ω).group ∧
        μ.map (fun p => (quantile ρ.fst ω p.1,p.2)) = (ρ ω).map lift := by
  intro ρ R hU hT
  let _ : IsMarkovKernel ρ := fullAreaLeafTimeKernel_isMarkov Γ hΓ times hTimes contourTime hContour
  intro ω π lift μ
  have hπ : Measurable π := OrbitSurface.measurable_projection (l ω).group
  have hLift : Measurable lift := measurable_fst.prodMk (hπ.comp measurable_snd)
  have hQuant : Measurable (quantile ρ.fst ω) :=
    (measurable_quantile ρ.fst).comp (measurable_const.prodMk measurable_id)
  let quantU (p : I × ℍ) := (quantile ρ.fst ω p.1,p.2)
  let quantL (p : I × OrbitSurface (l ω).group) := (quantile ρ.fst ω p.1,p.2)
  have hQuantU : Measurable quantU := (hQuant.comp measurable_fst).prodMk measurable_snd
  have hQuantL : Measurable quantL := (hQuant.comp measurable_fst).prodMk measurable_snd
  have hSnd := fullAreaLeafTime_quantile_upstairs_marginal Γ hΓ
    times hTimes contourTime hContour R hT ω
  refine ⟨?_,?_,?_⟩
  · change ((R ω).map lift).map Prod.fst = _
    rw [Measure.map_map measurable_fst hLift]
    change (R ω).map Prod.fst = _
    rw [← Kernel.fst_apply,hU,Kernel.const_apply]
  · change ((R ω).map lift).map Prod.snd = _
    rw [Measure.map_map measurable_snd hLift]
    change (R ω).map (π ∘ Prod.snd) = _
    rw [← Measure.map_map hπ measurable_snd,hSnd,fullAreaUpstairsKernel_map_lift_projection]
  · change ((R ω).map lift).map quantL = _
    rw [Measure.map_map hQuantL hLift]
    change (R ω).map (lift ∘ quantU) = _
    rw [← Measure.map_map hLift hQuantU,hT ω]

/-- The literal full-area quantile sampler has the same exact raw
quotient point in the uniform-time and nearest-leaf-time joint laws.
Its physical and uniform marginals are both proved on this one sampler. -/
theorem fullAreaLeafTime_quantile_orbit_measure
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (l : ∀ ω, SL2Lift (Deck (Γ ω).val))
    [∀ ω, DiscreteTopology (l ω).group] [∀ ω, IsCancelSMul (l ω).group ℍ]
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    let ρ := fullAreaLeafTimeKernel Γ hΓ times contourTime
    ∃ (R : Kernel Ω (I × ℍ)) (_ : IsMarkovKernel R),
      R.fst = Kernel.const Ω (volume : Measure I) ∧
      (∀ ω, (R ω).map (fun p => (quantile ρ.fst ω p.1,p.2)) = ρ ω) ∧
      ∀ ω, let π := OrbitSurface.projection (l ω).group
        let lift (p : I × ℍ) := (p.1,π p.2)
        let μ := (R ω).map lift
        μ.map Prod.fst = (volume : Measure I) ∧
        μ.map Prod.snd = (OrbitSurface.area (l ω).group univ)⁻¹ • OrbitSurface.area (l ω).group ∧
        μ.map (fun p => (quantile ρ.fst ω p.1,p.2)) = (ρ ω).map lift := by
  intro ρ
  let _ : IsMarkovKernel ρ := fullAreaLeafTimeKernel_isMarkov Γ hΓ times hTimes contourTime hContour
  obtain ⟨R,hR,_,hU,_,hT,_⟩ := conditional_resampling_kernel ρ
  exact ⟨R,hR,hU,hT,fullAreaLeafTime_quantile_orbit_marginals Γ hΓ l
    times hTimes contourTime hContour R hU hT⟩

end WP.V5.Brownian
