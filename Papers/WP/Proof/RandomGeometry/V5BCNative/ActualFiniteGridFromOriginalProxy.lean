import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOrdinaryProxyJointIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCoupledGridLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxySaturateAtOriginalScale

/-! The identified joint proxy limit controls the exact maximum on
the original finite leaf grid, at the original Y.13 distance scale. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure WP.External WP.External.HyperbolicPacking

universe u v w

private theorem original_joint_lifetime_marginal
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (code : Ω → LifetimeLabelPaths) (hCode : Measurable code)
    (hMarginal : Q.map code = normalizedFiniteSnakeLaw.toMeasure) :
    Q.map (fun w => (code w).1) = normalizedExcursionRadialBridgeLaw.toMeasure := by
  change Q.map (Prod.fst ∘ code) = _
  rw [← Measure.map_map measurable_fst hCode, hMarginal]
  exact normalizedFiniteSnakeLaw_fst

/-- The classical excursion interior property transfers to every exact
joint extraction via its original normalized lifetime marginal. The
positive height multiplier preserves each of its local minima. -/
theorem ae_actual_scaled_excursion_interior_of_code
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (code : Ω → LifetimeLabelPaths) (hCode : Measurable code)
    (hMarginal : Q.map code = normalizedFiniteSnakeLaw.toMeasure)
    (a : ℝ) (ha : 0 < a)
    (hInterior : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => e u) i → IsLocalMin (fun u : I => e u) j → e i ≠ e j)) :
    ∀ᵐ w ∂Q,
      (∀ x ∈ Ioo (0:I) 1, 0 < (a • (code w).1) x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => (a • (code w).1) u) i →
        IsLocalMin (fun u : I => (a • (code w).1) u) j →
        (a • (code w).1) i ≠ (a • (code w).1) j) := by
  let e (w : Ω) := (code w).1
  have hMap : ∀ᵐ y ∂Q.map e,
      (∀ x ∈ Ioo (0:I) 1, 0 < y x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => y u) i → IsLocalMin (fun u : I => y u) j → y i ≠ y j) := by
    rw [original_joint_lifetime_marginal Q code hCode hMarginal]
    exact hInterior
  have hAE := ae_of_ae_map hCode.fst.aemeasurable hMap
  filter_upwards [hAE] with w hw
  have hMin (i : I) (hi : IsLocalMin (fun u : I => (a • e w) u) i) :
      IsLocalMin (fun u : I => e w u) i := by
    filter_upwards [hi] with u hu
    change a * e w i ≤ a * e w u at hu
    exact le_of_not_gt fun hgt => (not_lt_of_ge hu) (mul_lt_mul_of_pos_left hgt ha)
  refine ⟨fun x hx => mul_pos ha (hw.1 x hx),?_⟩
  intro i j hi hj hij hiMin hjMin hEq
  exact hw.2 i j hi hj hij (hMin i hiMin) (hMin j hjMin) (mul_left_cancel₀ ha.ne' hEq)

private theorem actualFiniteLeafPairProxyError_tendsto_of_uniform_chain_limit
    (F : ClassicalFiniteGeometrySource) (size : ℕ → ℕ) (tree : ℕ → StrictFiniteTree 0)
    (code : LifetimeLabelPaths)
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) * actualFiniteContourProxyDistance F (size n) (tree n) s t -
        cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) s t).toReal| < ε) :
    Tendsto (fun n => actualFiniteLeafPairProxyError F (size n) (tree n) code) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hProxy (ε/2) (by positivity)] with n hn
  let f (p : Fin (size n+1) × Fin (size n+1)) : ℝ :=
    let s := actualFiniteContourLeafTimes (size n) (tree n) p.1
    let t := actualFiniteContourLeafTimes (size n) (tree n) p.2
    |((size n:ℝ)+1)^(-(1/4:ℝ)) * actualFiniteContourProxyDistance F (size n) (tree n) s t -
      cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) s t).toReal|
  have hCast : ((size n+1 : ℕ):ℝ) = (size n:ℝ)+1 := by simp only [Nat.cast_add, Nat.cast_one]
  change dist (actualFiniteLeafPairProxyError F (size n) (tree n) code) 0 < ε
  have hSup : actualFiniteLeafPairProxyError F (size n) (tree n) code = ⨆ p, f p := by
    unfold actualFiniteLeafPairProxyError
    apply congrArg (fun g : Fin (size n+1) × Fin (size n+1) → ℝ => ⨆ p, g p)
    funext p
    change |(((size n+1 : ℕ):ℝ))^(-(1/4:ℝ)) * _ - _| = f p
    rw [hCast]
    rfl
  have hBound (p : Fin (size n+1) × Fin (size n+1)) : f p ≤ ε/2 :=
    (hn (actualFiniteContourLeafTimes (size n) (tree n) p.1)
      (actualFiniteContourLeafTimes (size n) (tree n) p.2)).le
  have hUpper : (⨆ p, f p) ≤ ε/2 := ciSup_le hBound
  have hSmall : ε/2 < ε := by linarith
  let p₀ : Fin (size n+1) × Fin (size n+1) := (0,0)
  have hNonnegative : 0 ≤ f p₀ := abs_nonneg _
  have hLower : 0 ≤ ⨆ p, f p := hNonnegative.trans (le_ciSup (Set.finite_range f).bddAbove p₀)
  rw [hSup, Real.dist_eq, sub_zero, abs_of_nonneg hLower]
  exact hUpper.trans_lt hSmall

attribute [local irreducible] originalOrdinaryChainKernel

variable {P₀ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P₀}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {F : ClassicalFiniteGeometrySource}

/-- In the original Y.13 extraction the complete scaled joint proxy
need only have a continuous unidentified limit. Its almost-sure
comparison with the finite Brownian leaf grid follows from the exact
WP cusp-rerooting proof and the classical sphere minimum-root law. -/
theorem ae_actualFiniteLeafPairProxyError_tendsto_of_original_joint_limit
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop) (hs : ∀ n, WP.Stable 0 (size n+2))
    (dict : ∀ n, ClassicalFiniteWPDictionary B (size n) (hs n) (U.typeData 0 (size n+2) (hs n)) F)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, Q.map (tree n) = strictFiniteBCTreeLaw (size n))
    (code : Ω → LifetimeLabelPaths) (hCode : Measurable code)
    (hMarginal : Q.map code = normalizedFiniteSnakeLaw.toMeasure)
    (hPublished : PublishedBrownianMinimumDistanceLaw)
    (a : ℝ) (ha : 0 < a) (D : Ω → C(I × I,ℝ))
    (hD : Measurable (fun x : Ω × (I × I) => D x.1 x.2))
    (hProfile : ∀ᵐ w ∂Q, (∀ x ∈ Ioo (0:I) 1, 0 < (a • (code w).1) x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => (a • (code w).1) u) i →
        IsLocalMin (fun u : I => (a • (code w).1) u) j →
        (a • (code w).1) i ≠ (a • (code w).1) j))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val) atTop
      (𝓝 ((a • (code w).1).comp ⟨Subtype.val, continuous_subtype_val⟩)))
    (hLabels : ∀ᵐ w ∂Q, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s -
        ((2*cWP) • (code w).2) s| < ε)
    (hProxy : ∀ᵐ w ∂Q, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (size n) (tree n w) s t-D w (s,t)| < ε) :
    ∀ᵐ w ∂Q, Tendsto
      (fun n => actualFiniteLeafPairProxyError F (size n) (tree n w) (code w)) atTop (𝓝 0) := by
  have hb : 0 < 2 * cWP := mul_pos (by norm_num) actual_cWP_pos
  let E (w : Ω) : C(ℝ,ℝ) := a • (code w).1
  let Z (w : Ω) : C(ℝ,ℝ) := (2*cWP) • (code w).2
  have hE : Measurable E := (continuous_const_smul a).measurable.comp hCode.fst
  have hZ : Measurable Z := (continuous_const_smul (2*cWP)).measurable.comp hCode.snd
  have hRoot : IdentDistrib
      (fun x : Ω × (I × I) => originalOrdinaryChainKernel (E x.1) (Z x.1) x.2)
      (fun x : Ω × (I × I) => originalOrdinaryChainKernel (E x.1) (Z x.1)
        (originalContourLabelFirstMinimum (Z x.1),x.2.1)) (Q.prod volume) (Q.prod volume) := by
    unfold E Z
    simp only [originalContourLabelFirstMinimum_smul _ _ hb]
    exact actual_scaled_chain_minimum_reroot_law Q code hCode hMarginal hPublished a (2*cWP) ha hb
  have hEndsMap : ∀ᵐ e : C(ℝ,ℝ) ∂Q.map (fun w => (code w).1), e 0 = 0 ∧ e 1 = 0 := by
    rw [original_joint_lifetime_marginal Q code hCode hMarginal]
    exact ae_endpoints_normalizedExcursionRadialBridgeLaw
  have hEnds : ∀ᵐ w ∂Q, (code w).1 0 = 0 ∧ (code w).1 1 = 0 :=
    ae_of_ae_map hCode.fst.aemeasurable hEndsMap
  have hProfile' : ∀ᵐ w ∂Q, E w 0 = 0 ∧ E w 1 = 0 ∧
      (∀ x ∈ Ioo (0:I) 1, 0 < E w x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => E w u) i → IsLocalMin (fun u : I => E w u) j →
        E w i ≠ E w j) := by
    filter_upwards [hEnds, hProfile] with w hEnd hRest
    refine ⟨?_, ?_, hRest⟩
    · simp only [E, ContinuousMap.smul_apply, smul_eq_mul, hEnd.1, mul_zero]
    · simp only [E, ContinuousMap.smul_apply, smul_eq_mul, hEnd.2, mul_zero]
  have hID := ae_actual_ordinary_proxy_eq_chain_of_joint_limit U hRelabel Q size hSizes hs dict
    tree hTree hLaw E Z D hE hZ hD hProfile' hHeight hLabels hProxy hRoot
  filter_upwards [hID, hProxy] with w hw hp
  apply actualFiniteLeafPairProxyError_tendsto_of_uniform_chain_limit F size (fun n => tree n w) (code w)
  intro ε hε
  filter_upwards [hp ε hε] with n hn
  intro s t
  have hEval : D w (s,t) =
      cWP*(chainEDistance (finiteTreeSame 1 (code w).1) (finiteCost 1 (code w).2) s t).toReal :=
    (congrArg (fun p : C(I×I,ℝ) => p (s,t)) hw).trans
      (originalOrdinaryChainKernel_at_original_cWP (code w).1 (code w).2 a ha s t)
  simpa only [hEval] using hn s t

/-- The original further-subsequence source needs the raw joint
limit in BC (68). Its proxy is identified in Lean on each extraction,
so convergence to the Brownian chain is supplied to the finite
measured limit instead of assumed in the leaf-grid input. -/
theorem bcFiniteCoupledLeafGridSources_of_original_joint_limits
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
    (dict : ∀ k, ClassicalFiniteWPDictionary B (k+1) (hs k) (U.typeData 0 ((k+1)+2) (hs k)) F)
    (hPublished : PublishedBrownianMinimumDistanceLaw) (a : ℝ) (ha : 0 < a)
    (hExtract : ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (further : ℕ → ℕ), StrictMono further ∧
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
          let _ := mΩ
          ∃ (Q : Measure Ω) (_hQ : IsProbabilityMeasure Q)
            (tree : ℕ → Ω → StrictFiniteTree 0) (code : Ω → LifetimeLabelPaths)
            (D : Ω → C(I×I,ℝ)),
            let size (n : ℕ) := sub (further n) + 1
            (∀ n, Measurable (tree n)) ∧ Measurable code ∧
            (∀ n, Q.map (tree n) = strictFiniteBCTreeLaw (size n)) ∧
            Q.map code = normalizedFiniteSnakeLaw.toMeasure ∧
            Measurable (fun p : Ω × (I×I) => D p.1 p.2) ∧
            (∀ᵐ w ∂Q, (∀ x ∈ Ioo (0:I) 1, 0 < (a • (code w).1) x) ∧
              (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
                IsLocalMin (fun u : I => (a • (code w).1) u) i →
                IsLocalMin (fun u : I => (a • (code w).1) u) j →
                (a • (code w).1) i ≠ (a • (code w).1) j)) ∧
            (∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
              atTop (𝓝 ((a • (code w).1).comp ⟨Subtype.val,continuous_subtype_val⟩))) ∧
            (∀ᵐ w ∂Q, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
              |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s -
                ((2*cWP) • (code w).2) s| < ε) ∧
            (∀ᵐ w ∂Q, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
              |((size n:ℝ)+1)^(-(1/4:ℝ)) *
                actualFiniteContourProxyDistance F (size n) (tree n w) s t - D w (s,t)| < ε)) :
    BCFiniteCoupledLeafGridSources F normalizedFiniteSnakeLaw := by
  intro sub hSub
  obtain ⟨further,hFurther,Ω,mΩ,hData⟩ := hExtract sub hSub
  let _ := mΩ
  obtain ⟨Q,hQ,tree,code,D,hTree,hCode,hTreeLaw,hCodeLaw,hD,hProfile,hHeight,hLabels,hProxy⟩ := hData
  let _ := hQ
  let size (n : ℕ) := sub (further n) + 1
  have hSize : Tendsto size atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hSub.tendsto_atTop.comp hFurther.tendsto_atTop)
  have hGrid := ae_actualFiniteLeafPairProxyError_tendsto_of_original_joint_limit
    U hRelabel Q size hSize (fun n => hs (sub (further n))) (fun n => dict (sub (further n)))
    tree hTree hTreeLaw code hCode hCodeLaw hPublished a ha D hD hProfile hHeight hLabels hProxy
  exact ⟨further,hFurther,Ω,mΩ,Q,hQ,tree,code,
    (fun w => (a • (code w).1).comp ⟨Subtype.val,continuous_subtype_val⟩),
    hTree,hCode,hTreeLaw,hCodeLaw,hHeight,hGrid⟩

end WP.V5.Brownian.BC
