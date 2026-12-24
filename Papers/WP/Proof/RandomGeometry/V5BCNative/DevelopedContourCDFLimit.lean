import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedContourTimeArea

/-! A bound on the original full-area contour prefixes supplies the conditional
weak convergence required at the nearest-leaf step in (Y.13). -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology UpperHalfPlane unitInterval BigOperators

namespace WP.V5.Brownian.BC
open WP.V5.Brownian.Classical WP.V5.Brownian.Classical.ConditionalTransport
open WP.V5.Local WP.V5.Local.Representation

private theorem levyProkhorovDist_le_cdfDefect {Ω : Type*} [MeasurableSpace Ω]
    (q : Kernel Ω I) [IsMarkovKernel q] (ω : Ω) :
    levyProkhorovDist (realLaw q ω).toMeasure uniformUnitInterval.toMeasure ≤ cdfDefect q ω := by
  let f : I → ℝ := fun u => (quantile q ω u : ℝ)
  let g : I → ℝ := Subtype.val
  have hf : Measurable f := measurable_subtype_coe.comp
    ((measurable_quantile q).comp (measurable_const.prodMk measurable_id))
  have hg : Measurable g := measurable_subtype_coe
  have hfLaw : (volume : Measure I).map f = (realLaw q ω).toMeasure := by
    simp only [realLaw, ProbabilityMeasure.toMeasure_map]
    change (volume : Measure I).map f = (q ω).map g
    rw [← (quantile_hasLaw q ω).map_eq]
    exact (Measure.map_map hg
      ((measurable_quantile q).comp (measurable_const.prodMk measurable_id))).symm
  have hgLaw : (volume : Measure I).map g = uniformUnitInterval.toMeasure :=
    unitInterval.measurePreserving_coe.map_eq
  have hError (u : I) : |f u - g u| ≤ cdfDefect q ω :=
    quantile_displacement_le_cdfDefect q ω u
  apply levyProkhorovDist_le_of_forall_le _ _ ((abs_nonneg _).trans (hError (0 : I)))
  intro r s hr hs
  rw [← hfLaw, ← hgLaw, Measure.map_apply hf hs, Measure.map_apply hg isOpen_thickening.measurableSet]
  have hSub : f ⁻¹' s ⊆ g ⁻¹' thickening r s := by
    intro u hu
    refine mem_thickening_iff.mpr ⟨f u,hu,?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    exact (hError u).trans_lt hr
  exact (measure_mono hSub).trans (le_add_of_nonneg_right bot_le)

/-- A quotient-invariant contour readout has the same law under the original
upstairs Dirichlet sample and the normalized area of the quotient. -/
theorem fullAreaContourTimeKernel_eq_map_areaRootLaw {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω)
    (readout : OrbitSurface (Γ ω).val → I) (hReadout : Measurable readout)
    (hUpstairs : ∀ᵐ z ∂(fullAreaUpstairsKernel (Γ ω)),
      contourTime (ω,z) = readout (projection (Γ ω).val z)) :
    fullAreaContourTimeKernel Γ hΓ contourTime ω = (areaRootLaw (Γ ω).val).map readout := by
  rw [fullAreaContourTimeKernel_apply Γ hΓ contourTime hContour]
  calc
    _ = (fullAreaUpstairsKernel (Γ ω)).map (readout ∘ projection (Γ ω).val) :=
      Measure.map_congr hUpstairs
    _ = _ := by
      rw [← Measure.map_map hReadout (measurable_projection _),
        fullAreaUpstairsKernel_map_projection]

/-- Uncovered original area is the only additional contribution to
the full-area CDF beyond the normalized angles of the developed windows. -/
theorem fullAreaContourTimeKernel_cdfDefect_le_red_windows {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω)
    (readout : OrbitSurface (Γ ω).val → I) (hReadout : Measurable readout)
    (hUpstairs : ∀ᵐ z ∂(fullAreaUpstairsKernel (Γ ω)),
      contourTime (ω,z) = readout (projection (Γ ω).val z))
    (abscissa : I → ℝ) (hA : StrictMono abscissa) (hCont : Continuous abscissa)
    {m : ℕ} (c R a b : Fin m → ℝ) (hR : ∀ i, 0 < R i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ Real.pi)
    (hS : ∀ i, redArcAbscissas (c i) (R i) (a i) (b i) ⊆ Icc (abscissa ⊥) (abscissa ⊤))
    (hDis : Pairwise fun i j => Disjoint (redArcAbscissas (c i) (R i) (a i) (b i))
      (redArcAbscissas (c j) (R j) (a j) (b j))) (r : ℝ) :
    let G := (Γ ω).val
    let win (i : Fin m) := developedAbove (redArcBottom (c i) (R i))
      (redArcAbscissas (c i) (R i) (a i) (b i)) 0
    let D := ⋃ i, win i
    let μ := areaRootLaw G
    InjOn (projection G) D →
    (∀ z ∈ D, readout (projection G z) = developedContourTime abscissa z.re) →
    (∀ (t : I) (q : Fin m → ℝ), (∀ i, q i ∈ Icc (a i) (b i)) →
      (∀ i, redArcAbscissas (c i) (R i) (a i) (b i) ∩ Iio (abscissa t) =
        redArcAbscissas (c i) (R i) (q i) (b i)) →
      |((area G univ)⁻¹ * ∑ i, ENNReal.ofReal (b i - q i)).toReal - (t : ℝ)| ≤ r) →
    cdfDefect (fullAreaContourTimeKernel Γ hΓ contourTime) ω ≤
      r + μ.real (projection G '' D)ᶜ := by
  intro G win D μ hInj hRead hAngle
  let : IsProbabilityMeasure μ := areaRootLaw_isProbability (Γ ω)
  have hLaw := fullAreaContourTimeKernel_eq_map_areaRootLaw Γ hΓ contourTime hContour ω
    readout hReadout hUpstairs
  apply csSup_le
  · exact ⟨_, (0 : I), rfl⟩
  rintro _ ⟨t,rfl⟩
  let strict := projection G '' {z : ℍ | z ∈ D ∧ developedContourTime abscissa z.re < t}
  let level := projection G '' {z : ℍ | z ∈ D ∧ developedContourTime abscissa z.re = t}
  let E := readout ⁻¹' Iic t
  let uncovered := (projection G '' D)ᶜ
  obtain ⟨q,hq,hCut,hMass⟩ := native_normalized_red_windows_contour_prefix_area G abscissa hA hCont
    c R a b hR ha hab hb hS hDis hInj t 0 le_rfl
  change μ strict = _ at hMass
  simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hMass
  have hStrict : |μ.real strict - (t : ℝ)| ≤ r := by
    simpa only [measureReal_def,hMass] using hAngle t q hq hCut
  have hLevel : μ level = 0 := by
    apply measure_mono_null (t := ⋃ i, projection G '' {z : ℍ |
      z ∈ win i ∧ developedContourTime abscissa z.re = t})
    · rintro _ ⟨z,⟨hz,ht⟩,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,z,⟨hi,ht⟩,rfl⟩
    · apply measure_iUnion_null
      intro i
      exact native_normalized_developed_contour_level_area_zero G abscissa hA hCont
        (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i))
        (by unfold redArcBottom; fun_prop) measurableSet_Ioo (hS i) t 0
        (hInj.mono (subset_iUnion win i))
  have hLower : μ.real strict ≤ μ.real E := by
    apply measureReal_mono
    · rintro _ ⟨z,⟨hz,ht⟩,rfl⟩
      change readout (projection G z) ≤ t
      rw [hRead z hz]
      exact ht.le
    · exact measure_ne_top μ E
  have hUpper : μ.real E ≤ μ.real strict + μ.real uncovered := by
    have hIncl : E ⊆ strict ∪ (level ∪ uncovered) := by
      intro y hy
      by_cases hCov : y ∈ projection G '' D
      · obtain ⟨z,hz,rfl⟩ := hCov
        have ht : developedContourTime abscissa z.re ≤ t := by
          change readout (projection G z) ≤ t at hy
          rwa [hRead z hz] at hy
        rcases lt_or_eq_of_le ht with hlt | heq
        · exact Or.inl ⟨z,⟨hz,hlt⟩,rfl⟩
        · exact Or.inr (Or.inl ⟨z,⟨hz,heq⟩,rfl⟩)
      · exact Or.inr (Or.inr hCov)
    calc
      _ ≤ μ.real (strict ∪ (level ∪ uncovered)) := measureReal_mono hIncl
      _ ≤ μ.real strict + μ.real (level ∪ uncovered) := measureReal_union_le _ _
      _ ≤ μ.real strict + μ.real uncovered := by
        have h := measureReal_union_le (μ := μ) level uncovered
        simp only [measureReal_def,hLevel,ENNReal.toReal_zero,zero_add] at h
        exact add_le_add le_rfl h
  rw [hLaw,measureReal_def,Measure.map_apply hReadout measurableSet_Iic, ← measureReal_def]
  change |μ.real E - (t : ℝ)| ≤ r + μ.real uncovered
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hStrict).1,measureReal_nonneg (μ := μ) (s := uncovered)],
    by linarith [(abs_le.mp hStrict).2]⟩

/-- The actual nearest-leaf time marginal tends to uniform if the original
full-area contour CDF is asymptotically uniform and the leaf mesh vanishes. -/
theorem fullAreaLeafTimeKernel_weak_of_contour_cdf_and_mesh_along_sizes {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ)
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (times : ∀ n, Ω n → Fin (size n + 1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (mesh : ∀ n, Ω n → ℝ) (hNonnegative : ∀ n ω, 0 ≤ mesh n ω)
    (hMesh : ∀ n ω (s : I), ∃ i, |(s : ℝ) - times n ω i| ≤ mesh n ω)
    (hGap : ∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ mesh n ω}) atTop (𝓝 0)) :
    let raw n := fullAreaContourTimeKernel (Γ n) (hΓ n) (contourTime n)
    let round n := (fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)).fst
    let _ : ∀ n, IsMarkovKernel (round n) := fun n => by
      let := fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n)
        (contourTime n) (hContour n)
      infer_instance
    (∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ cdfDefect (raw n) ω}) atTop (𝓝 0)) →
      WeakInProbabilityToUniform P round := by
  intro raw round hRound hCDF
  let := hRound
  let (n : ℕ) : IsMarkovKernel (raw n) :=
    fullAreaContourTimeKernel_isMarkov (Γ n) (hΓ n) (contourTime n) (hContour n)
  have hWeak : WeakInProbabilityToUniform P raw := by
    apply (weak_probability_iff_levyProkhorov P raw).mpr
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCDF ε hε)
      (fun _ => bot_le)
    intro n
    exact measure_mono (fun ω hω => hω.trans (levyProkhorovDist_le_cdfDefect (raw n) ω))
  exact fullAreaLeafTimeKernel_weak_of_contour_and_mesh_along_sizes P size Γ hΓ times hTimes contourTime
    hContour mesh hNonnegative hMesh hGap hWeak

/-- The original natural-size specialization. -/
theorem fullAreaLeafTimeKernel_weak_of_contour_cdf_and_mesh {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (times : ∀ n, Ω n → Fin (n + 1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (mesh : ∀ n, Ω n → ℝ) (hNonnegative : ∀ n ω, 0 ≤ mesh n ω)
    (hMesh : ∀ n ω (s : I), ∃ i, |(s : ℝ) - times n ω i| ≤ mesh n ω)
    (hGap : ∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ mesh n ω}) atTop (𝓝 0)) :
    let raw n := fullAreaContourTimeKernel (Γ n) (hΓ n) (contourTime n)
    let round n := (fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)).fst
    let _ : ∀ n, IsMarkovKernel (round n) := fun n => by
      let := fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n)
        (contourTime n) (hContour n)
      infer_instance
    (∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ cdfDefect (raw n) ω}) atTop (𝓝 0)) →
      WeakInProbabilityToUniform P round := by
  exact fullAreaLeafTimeKernel_weak_of_contour_cdf_and_mesh_along_sizes P id Γ hΓ times hTimes contourTime hContour mesh hNonnegative hMesh hGap


end WP.V5.Brownian.BC
