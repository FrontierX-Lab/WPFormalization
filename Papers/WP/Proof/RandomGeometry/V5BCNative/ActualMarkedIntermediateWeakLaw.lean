import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualIntermediateFiniteMark
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateGoodWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Support

/-! Apply (Y.13) through the original integer-size reindexing on the
literal marked finite law used by the finite–infinite coupling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal unitInterval MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SurfaceRooting
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicModel.OrbitSurface

local instance markedWeakLiftDiscrete (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.lift_discrete _ (finiteMarkedLift F q)

local instance markedWeakLiftFree (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (markedGroup F q).property.2
  exact CoherentLift.lift_free _ (finiteMarkedLift F q)

local instance markedWeakLiftCusps (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    Fintype (ParabolicCuspClass (finiteMarkedLift F q).group) := by
  let _ : Finite (ParabolicCuspClass (finiteMarkedLift F q).group) :=
    finite_parabolicCuspClass _ (finiteMarkedLift_area_ne_top F q)
  exact Fintype.ofFinite _

private theorem strictMarkedLaw_ae_size (N : ℕ) (hN : 0 < N) :
    ∀ᵐ q ∂strictMarkedLaw N, (forgetMark q.val).1.numLeaves = N := by
  have hTree : ∀ᵐ t ∂fixedSizeTreeMeasure 0 N, t.1.numLeaves = N := by
    rw [← CriticalNormalization.actual_fixedSize_is_critical_conditioning 0
      ⟨le_rfl,Real.pi_pos⟩ N hN]
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_mem (CoefficientRoot.measurableSet_nonrootSize N)) _
  have hTree' : ∀ᵐ t ∂(markedCodeLaw 0 N).map forgetMark, t.1.numLeaves = N := by
    rwa [markedCodeLaw_forget]
  have hMarked := ae_of_ae_map measurable_forgetMark.aemeasurable hTree'
  have hMarked' : ∀ᵐ q ∂(strictMarkedLaw N).map (Subtype.val : StrictMarkedCode → MarkedCode),
      (forgetMark q).1.numLeaves = N := by
    rwa [strictMarkedLaw_map_val N hN]
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hMarked'

/-- The actual strict marked surface has the area given by the original
number of finite nonroot leaves. -/
theorem finiteMarkedLift_exact_area (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    area (finiteMarkedLift F q).group univ =
      ENNReal.ofReal (2 * Real.pi * ((forgetMark q.val).1.numLeaves : ℝ)) := by
  let l := finiteMarkedLift F q
  let t := forgetMark q.val
  let R := F.realize ⟨t,q.property⟩
  have hA : WP.V5.Local.Representation.area (markedGroup F q) univ = area l.group univ := by
    have h := (liftForward_measurePreserving (markedGroup F q) l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ] using h.symm
  exact hA.symm.trans (R.geometry.area_mass.trans (finite_realization_area t R))

private def markedFiniteLengthScale (N : ℕ) : ℝ := ((N+1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)

private theorem markedFiniteLengthScale_pos (N : ℕ) : 0 < markedFiniteLengthScale N :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos N) _

/-- The literal original finite sphere of (Y.13) on the same strict marked
carrier and with its own normalized full projected area. -/
def finiteMarkedNormalizedClass (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (q : StrictMarkedCode) : CompactGHP :=
  let l := finiteMarkedLift F q
  let o := projection l.group (developedPoint F q)
  toCompactGHP (originalSphereScaledTrimPointedMeasured l.group o
    (finiteMarkedLift_area_ne_top F q) (markedFiniteLengthScale N)⁻¹
    (inv_pos.mpr (markedFiniteLengthScale_pos N)))

theorem measurable_finiteMarkedNormalizedClass (F : ClassicalFiniteGeometrySource) (N : ℕ) :
    Measurable (finiteMarkedNormalizedClass F N) :=
  measurable_originalSphereScaledTrimPointedMeasured (markedGroup F) (measurable_markedGroup F)
    (finiteMarkedLift F) (developedPoint F) (measurable_developedPoint F)
    (finiteMarkedLift_area_ne_top F) _ (inv_pos.mpr (markedFiniteLengthScale_pos N))

/-- The normalized compact finite law of (Y.13) on the original strict
finite WP marked source. -/
def finiteMarkedNormalizedCompactLaw (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (hN : 0 < N) : ProbabilityMeasure CompactGHP := by
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  exact ⟨(strictMarkedLaw N).map (finiteMarkedNormalizedClass F N),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteMarkedNormalizedClass F N).aemeasurable).mpr inferInstance⟩

/-- The paper's (S_n) has (n+1) cusps, and its strict marked source
therefore has size (n-1) in the Lean tree law. -/
def finiteMarkedPaperCompactLaw (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (hn : 1 < n) : ProbabilityMeasure CompactGHP :=
  finiteMarkedNormalizedCompactLaw F (n-1) (by omega)

/-- Exact coefficient and measure readout for the compact law in (Y.13). -/
theorem finiteMarkedPaperCompactLaw_toMeasure (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (hn : 1 < n) :
    let s := (n : ℝ)^(-(1/4:ℝ))
    let hs := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n)) (-(1/4:ℝ))
    (finiteMarkedPaperCompactLaw F n hn).toMeasure =
      (strictMarkedLaw (n-1)).map (fun q =>
        toCompactGHP (originalSphereScaledTrimPointedMeasured (finiteMarkedLift F q).group
          (projection (finiteMarkedLift F q).group (developedPoint F q))
          (finiteMarkedLift_area_ne_top F q) s hs)) := by
  intro s hs
  change (strictMarkedLaw (n-1)).map (finiteMarkedNormalizedClass F (n-1)) = _
  congr 1
  funext q
  let X (a : Ioi (0 : ℝ)) := toCompactGHP (originalSphereScaledTrimPointedMeasured
    (finiteMarkedLift F q).group (projection (finiteMarkedLift F q).group (developedPoint F q))
    (finiteMarkedLift_area_ne_top F q) a.val a.property)
  have hi : (n-1)+1 = n := by omega
  have he : (markedFiniteLengthScale (n-1))⁻¹ = s := by
    dsimp [markedFiniteLengthScale, s]
    rw [hi, Real.rpow_neg (Nat.cast_nonneg n)]
  exact congrArg X (Subtype.ext he :
    (⟨(markedFiniteLengthScale (n-1))⁻¹,
      inv_pos.mpr (markedFiniteLengthScale_pos (n-1))⟩ : Ioi (0 : ℝ)) = ⟨s,hs⟩)

/-- On the same actual area-rooted probability law, the prelimit has
(n) contour leaves, (n+1) cusp ends and original area (2π(n-1)). -/
theorem finiteMarkedPaper_ae_size_and_area (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (hn : 1 < n) :
    ∀ᵐ q ∂strictMarkedLaw (n-1),
      let R := F.realize ⟨forgetMark q.val,q.property⟩
      Nat.card {v : Vertex (.inl (forgetMark q.val)) //
        IsLeaf (.inl (forgetMark q.val)) v} = n ∧
      R.cusps.atlas.count = n+1 ∧
      area (finiteMarkedLift F q).group univ = ENNReal.ofReal (2 * Real.pi * ((n:ℝ)-1)) := by
  filter_upwards [strictMarkedLaw_ae_size (n-1) (by omega)] with q hq
  let R := F.realize ⟨forgetMark q.val,q.property⟩
  have hLeaves : Nat.card {v : Vertex (.inl (forgetMark q.val)) //
      IsLeaf (.inl (forgetMark q.val)) v} = (forgetMark q.val).1.numLeaves+1 := by
    simpa only [Nat.card_fin] using (Nat.card_congr R.leafLabels).symm
  have hCusps : R.cusps.atlas.count = (forgetMark q.val).1.numLeaves+2 := by
    simpa only [Nat.card_fin] using (Nat.card_congr R.cusps.labels).symm
  have hCast : (((n-1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hN : (forgetMark q.val).1.numLeaves+1 = n := by omega
  have hN' : (forgetMark q.val).1.numLeaves+2 = n+1 := by omega
  exact ⟨hLeaves.trans hN, hCusps.trans hN', by rw [finiteMarkedLift_exact_area, hq, hCast]⟩

private theorem finiteIntermediateCompactLaw_rescaling (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L) :
    let a := markedFiniteLengthScale N / L
    let ha := div_pos (markedFiniteLengthScale_pos N) hL
    let b := (2 * Real.pi * (N : ℝ) / (vWP * L^4)).toNNReal
    finiteIntermediateCompactLaw F N hN L hL =
      (finiteMarkedNormalizedCompactLaw F N hN).map (compactGHPRescale a ha b) := by
  intro a ha b
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply Subtype.ext
  change (finiteIntermediateCompactLaw F N hN L hL).toMeasure =
    ((finiteMarkedNormalizedCompactLaw F N hN).map (compactGHPRescale a ha b)).toMeasure
  rw [ProbabilityMeasure.toMeasure_map]
  change (strictMarkedLaw N).map (finiteMarkedIntermediateClass F L hL) =
    ((strictMarkedLaw N).map (finiteMarkedNormalizedClass F N)).map (compactGHPRescale a ha b)
  rw [Measure.map_map (compact_ghp_rescale_lipschitz a ha b).continuous.measurable
    (measurable_finiteMarkedNormalizedClass F N)]
  apply Measure.map_congr
  filter_upwards [strictMarkedLaw_ae_size N hN] with q hq
  let l := finiteMarkedLift F q
  let o := projection l.group (developedPoint F q)
  let hA := finiteMarkedLift_area_ne_top F q
  let d := markedFiniteLengthScale N
  have hd := markedFiniteLengthScale_pos N
  let s := d⁻¹
  have hs : 0 < s := inv_pos.mpr hd
  let X := originalSphereScaledTrimPointedMeasured l.group o hA s hs
  have hB : ((vWP*L^4)⁻¹).toNNReal * (area l.group univ).toNNReal = b := by
    apply NNReal.coe_injective
    have hDen := mul_pos actual_vWP_pos (pow_pos hL 4)
    have hNum : 0 ≤ 2 * Real.pi * (N : ℝ) := by positivity
    change ((↑((vWP*L^4)⁻¹).toNNReal) : ℝ) * (area l.group univ).toReal = (b : ℝ)
    rw [finiteMarkedLift_exact_area F q,hq,ENNReal.toReal_ofReal hNum,
      Real.coe_toNNReal _ (inv_nonneg.mpr hDen.le)]
    dsimp [b]
    rw [max_eq_left (div_nonneg hNum hDen.le)]
    ring
  have hRatio : L⁻¹ / s = a := by dsimp [s,a,d]; field_simp
  have hRescale := congrArg (fun t : Ioi (0 : ℝ) => scaleCompact X t.val t.property b)
    (Subtype.ext hRatio :
      (⟨L⁻¹ / s,div_pos (inv_pos.mpr hL) hs⟩ : Ioi (0 : ℝ)) = ⟨a,ha⟩)
  have he := actual_intermediate_wp_trim_rescaled l.group o hA L s hL hs
  change RootedMeasuredIsometry _
    (scaleCompact X (L⁻¹ / s) _ _).toPointedMeasured at he
  rw [hB,hRescale] at he
  exact Quot.sound he

/-- The canonical compact intermediate weak law follows from the original
finite law of (Y.13). The proof uses the exact same strict finite marks
and the printed fourth-power normalization. -/
theorem actualIntermediateCompactLawAt_weak_of_original_finite_law
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure (LifetimeLabelPaths × I))
    (hWeak : Tendsto (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) atTop
      (𝓝 (S.map (fun p => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)))))
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLim : Tendsto L atTop atTop) :
    Tendsto (fun n => actualIntermediateCompactLawAt F R α (L n) (hL n)) atTop
      (𝓝 (S.map (fun p => toCompactGHP (intermediateBrownianSphere R α hR hα p)))) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  let m (n : ℕ) := intermediateSize R α (L n)
  let k (n : ℕ) := m n - 2
  have hRL : Tendsto (fun n => R * L n / α) atTop atTop := by
    have h := hLim.const_mul_atTop (div_pos hR hα)
    convert h using 1
    funext n
    ring
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hRL)
  have hk : Tendsto k atTop atTop := (tendsto_sub_atTop_nat 2).comp hm
  let U (n : ℕ) := finiteMarkedNormalizedCompactLaw F (k n+1) (by omega)
  let a (n : ℕ) := markedFiniteLengthScale (k n+1) / L n
  have ha (n : ℕ) : 0 < a n := div_pos (markedFiniteLengthScale_pos _) (hL n)
  let b (n : ℕ) := (2 * Real.pi * ((k n+1 : ℕ) : ℝ) / (vWP*(L n)^4)).toNNReal
  let c := ((cWP * R / α)^4).toNNReal
  have hNorm := actual_intermediate_distance_and_area_normalization R α hR hα
  have hA : Tendsto a atTop (𝓝 (R / α)) := by
    apply (hNorm.1.comp hLim).congr'
    filter_upwards [hm.eventually_ge_atTop 2] with n hn
    have hs : (k n+1) + 1 = m n := by dsimp [k]; omega
    simp only [a,markedFiniteLengthScale,hs,m,Function.comp_apply]
  have hB : Tendsto b atTop (𝓝 c) := by
    apply (continuous_real_toNNReal.continuousAt.tendsto.comp (hNorm.2.comp hLim)).congr'
    filter_upwards [hm.eventually_ge_atTop 2] with n hn
    have hs : (k n+1) + 1 = m n := by dsimp [k]; omega
    have he : (((k n+1 : ℕ) : ℝ) + 1) = (m n : ℝ) := by exact_mod_cast hs
    have he' : ((k n+1 : ℕ) : ℝ) = (m n : ℝ)-1 := by linarith
    simp only [b,he',m,Function.comp_apply]
  have hRescale := compact_ghp_law_rescale_of_weak atTop U _ (hWeak.comp hk) a ha b
    (R / α) (div_pos hR hα) c hA hB
  let X (p : LifetimeLabelPaths × I) := toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)
  let f := compactGHPRescale (R / α) (div_pos hR hα) c
  have hf : Measurable f := (compact_ghp_rescale_lipschitz _ _ _).continuous.measurable
  have hX : Measurable X := measurable_originalMeasuredSphereLimitAt cWP actual_cWP_pos
  have hTarget : (S.map X).map f = S.map (fun p => toCompactGHP (intermediateBrownianSphere R α hR hα p)) := by
    apply Subtype.ext
    change ((S.map X).map f).toMeasure = (S.map _).toMeasure
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map hf hX]
    congr 1
    funext p
    exact compact_ghp_rescale_original_brownian_sphere (R / α) cWP (div_pos hR hα) actual_cWP_pos c p.1 p.2
  change Tendsto (fun n => (U n).map (compactGHPRescale (a n) (ha n) (b n))) atTop
    (𝓝 ((S.map X).map f)) at hRescale
  rw [hTarget] at hRescale
  apply hRescale.congr'
  filter_upwards [hm.eventually_ge_atTop 2] with n hn
  have he : max 1 (m n - 1) = k n + 1 := by
    dsimp [k]
    rw [max_eq_right (by omega : 1 ≤ m n-1)]
    omega
  change (finiteMarkedNormalizedCompactLaw F (k n+1) _).map
    (compactGHPRescale (a n) (ha n) (b n)) =
    finiteIntermediateCompactLaw F (max 1 (m n - 1)) _ (L n) (hL n)
  have hN :
      (⟨max 1 (m n - 1),lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩ :
        {j : ℕ // 0 < j}) = ⟨k n+1,by omega⟩ := Subtype.ext he
  have eLaw := congrArg (fun j : {j : ℕ // 0 < j} =>
    finiteIntermediateCompactLaw F j.val j.property (L n) (hL n)) hN
  exact (finiteIntermediateCompactLaw_rescaling F (k n+1) (by omega) (L n) (hL n)).symm.trans
    eLaw.symm

end WP.V5.Brownian.BC.WPQStarClassCoupling
