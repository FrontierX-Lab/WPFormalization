import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenGradient

/-! The distributional unit source of the original Green function
evaluates smooth cutoffs of Green levels. This is the energy-side
identity before identifying the physical level-set flux. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

omit [DiscreteTopology Γ] in
private theorem polarizedGradient_deck_invariant
    (O : Set (OrbitSurface Γ)) (u v : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ v) (z : ℂ))
    (g : Γ) (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ O) :
    (complexGradientDensity (realComplexLift Γ u + realComplexLift Γ v) (g • z) -
      complexGradientDensity (realComplexLift Γ u - realComplexLift Γ v) (g • z)) / 4 =
    (complexGradientDensity (realComplexLift Γ u + realComplexLift Γ v) z -
      complexGradientDensity (realComplexLift Γ u - realComplexLift Γ v) z) / 4 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
  let f := realComplexLift Γ u
  let w := realComplexLift Γ v
  have hG : 0 < G.val.det := by simp [G]
  have hZ : OrbitSurface.projection Γ (g • z) ∈ O := by rwa [OrbitSurface.projection_smul]
  have hf := hu (g • z) hZ
  have hw := hv (g • z) hZ
  have hPlus := complexGradientDensity_moebius G hG z (f + w) (hf.add hw)
  have hMinus := complexGradientDensity_moebius G hG z (f - w) (hf.sub hw)
  have hE₁ : (f + w) ∘ moebiusComplex G =ᶠ[𝓝 (z : ℂ)] f + w :=
    (realComplexLift_deck_neighborhood Γ u g z).add (realComplexLift_deck_neighborhood Γ v g z)
  have hE₂ : (f - w) ∘ moebiusComplex G =ᶠ[𝓝 (z : ℂ)] f - w :=
    (realComplexLift_deck_neighborhood Γ u g z).sub (realComplexLift_deck_neighborhood Γ v g z)
  simp only [complexGradientDensity, hE₁.fderiv_eq, hE₂.fderiv_eq] at hPlus hMinus
  change (complexGradientDensity (f + w) (G • z) - complexGradientDensity (f - w) (G • z)) / 4 =
    (complexGradientDensity (f + w) z - complexGradientDensity (f - w) z) / 4
  unfold complexGradientDensity
  rw [← hPlus, ← hMinus]

/-- The physical gradient pairing, defined on the original punctured
quotient by polarization of the existing Poincaré gradient density. -/
def quotientGradientPair (O : Set (OrbitSurface Γ)) (u v : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ v) (z : ℂ)) :
    OrbitSurface Γ → ℝ := by
  classical
  let F (z : ℍ) := if OrbitSurface.projection Γ z ∈ O then
    (complexGradientDensity (realComplexLift Γ u + realComplexLift Γ v) z -
      complexGradientDensity (realComplexLift Γ u - realComplexLift Γ v) z) / 4 else 0
  refine OrbitSurface.descend Γ F fun g z => ?_
  dsimp only [F]
  rw [OrbitSurface.projection_smul]
  split
  · exact polarizedGradient_deck_invariant Γ O u v hu hv g z ‹_›
  · rfl

omit [DiscreteTopology Γ] in
theorem quotientGradientPair_projection (O : Set (OrbitSurface Γ)) (u v : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ v) (z : ℂ))
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ O) :
    quotientGradientPair Γ O u v hu hv (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (fderiv ℝ (realComplexLift Γ u) (z : ℂ) 1 *
        fderiv ℝ (realComplexLift Γ v) (z : ℂ) 1 +
        fderiv ℝ (realComplexLift Γ u) (z : ℂ) Complex.I *
        fderiv ℝ (realComplexLift Γ v) (z : ℂ) Complex.I) := by
  unfold quotientGradientPair
  rw [OrbitSurface.descend_projection, ite_eq_left hz]
  have ha := (hu z hz).hasFDerivAt.add (hv z hz).hasFDerivAt
  have hs := (hu z hz).hasFDerivAt.sub (hv z hz).hasFDerivAt
  simp only [complexGradientDensity, ha.fderiv, hs.fderiv, add_apply, sub_apply]
  ring

omit [DiscreteTopology Γ] in
private theorem harmonic_green_differentiable (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ) (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} → DifferentiableAt ℝ (realComplexLift Γ u) (z : ℂ) :=
  fun z hz => (hHarmonic z hz).1.differentiableAt (by norm_num)

/-- The ordinary unit distributional source, restricted to compactly
supported C¹ tests constant near the pole. No coarea, level-set identity,
or uniform area bound is included in this property. -/
def HasGreenUnitSource [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) : Prop :=
  ∀ v : OrbitSurface Γ → ℝ, HasCompactSupport v → tsupport v ⊆ U →
    (v =ᶠ[𝓝 o] fun _ => v o) →
    ∀ hv : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
        ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ),
      (∫ q in U \ {o}, quotientGradientPair Γ (U \ {o}) u v
        (harmonic_green_differentiable Γ U o u hHarmonic)
        (fun z hz => (hv z hz).differentiableAt (by norm_num)) q ∂OrbitSurface.area Γ) = v o

/-- Test the actual weak unit source with a scalar cutoff of the Green
function. The energy density is the same physical gradient as in (X.7). -/
theorem actual_green_energy_cutoff_of_unit_source [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o})) (hBdy : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic)
    (a b : ℝ) (ha : 0 < a) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ)
    (hLow : ∀ s ≤ a, Φ s = 0) (hHigh : ∀ s ≥ b, Φ s = Φ b) :
    (∫ q in U \ {o}, deriv Φ (u q) * (greenGradientNorm Γ U o u hHarmonic q) ^ 2
      ∂OrbitSurface.area Γ) = Φ b := by
  classical
  let O := U \ {o}
  let v (q : OrbitSurface Γ) : ℝ := if q = o then Φ b else if q ∈ U then Φ (u q) else 0
  let D := positiveGreenSuperlevel U o u a
  have hD := positive_green_superlevel_open_and_closure U hU o ho u hCont hBdy hPole a ha
  have hSupp : Function.support v ⊆ D := by
    intro q hq
    by_cases hqo : q = o
    · exact hqo.symm ▸ (show o ∈ D from ⟨ho, Or.inl rfl⟩)
    have hqU : q ∈ U := by
      by_contra h
      exact hq (by simp [v, hqo, h])
    refine ⟨hqU, Or.inr ?_⟩
    by_contra h
    exact hq (by simp [v, hqo, hqU, hLow _ (le_of_not_gt h)])
  have hTsupp : tsupport v ⊆ closure D := closure_mono hSupp
  have hBound : HasCompactSupport v :=
    hCompact.of_isClosed_subset isClosed_closure
      (hTsupp.trans (closure_mono (fun _ hq => hq.1)))
  have hPoleConst : v =ᶠ[𝓝 o] fun _ => v o := by
    have hP := hPole.eventually_gt_atTop b
    rw [eventually_nhdsWithin_iff] at hP
    filter_upwards [hU.mem_nhds ho, hP] with q hq hVal
    by_cases hqo : q = o
    · rw [hqo]
    · have hB : b ≤ u q := (hVal hqo).le
      simp [v, hqo, hq, hHigh _ hB]
  have hOpen : IsOpen O := hU.sdiff isClosed_singleton
  have hGerm (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ O) :
      realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] Φ ∘ realComplexLift Γ u := by
    change ∀ᶠ w : ℂ in 𝓝 (z : ℂ), realComplexLift Γ v w = Φ (realComplexLift Γ u w)
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, Filter.eventually_map]
    have hn := (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds
      (hOpen.mem_nhds hz)
    filter_upwards [hn] with w hw
    have hwo : OrbitSurface.projection Γ w ≠ o := hw.2
    change realComplexLift Γ v (w : ℂ) = Φ (realComplexLift Γ u (w : ℂ))
    rw [realComplexLift_projection, realComplexLift_projection]
    simp only [v, ite_eq_right hwo, ite_eq_left hw.1]
  have hv (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ O) :
      ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ) :=
    ((hΦ.contDiffAt).comp _ ((hHarmonic z hz).1.of_le (by norm_num))).congr_of_eventuallyEq (hGerm z hz)
  have hE := hUnit v hBound (hTsupp.trans hD.2) hPoleConst hv
  rw [show v o = Φ b by simp [v]] at hE
  rw [← hE]
  apply setIntegral_congr_fun hOpen.measurableSet
  intro q hq
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  change deriv Φ (u (OrbitSurface.projection Γ z)) *
    (greenGradientNorm Γ U o u hHarmonic (OrbitSurface.projection Γ z)) ^ 2 = _
  rw [quotientGradientPair_projection _ _ _ _ _ _ z hq,
    greenGradientNorm_projection Γ U o u hHarmonic z hq]
  let F := realComplexLift Γ u
  have hDF := ((hΦ.differentiable (by norm_num) (F (z : ℂ))).hasDerivAt.hasFDerivAt.comp
    (z : ℂ) (harmonic_green_differentiable Γ U o u hHarmonic z hq).hasFDerivAt)
  have hDer : ∀ e : ℂ,
      fderiv ℝ (realComplexLift Γ v) (z : ℂ) e =
        deriv Φ (u (OrbitSurface.projection Γ z)) * fderiv ℝ F (z : ℂ) e := by
    intro e
    rw [(hGerm z hq).fderiv_eq, hDF.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    dsimp only [F]
    rw [realComplexLift_projection, mul_comm]
  rw [hDer, hDer, Real.sq_sqrt (by unfold complexGradientDensity; positivity)]
  unfold complexGradientDensity
  ring

end WP.V5.Local.ConformalWitness.AnchoredHull
