import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereTrimmedBorel
import Papers.WP.Proof.Local.DoublyPointedSurface.CompactCountability
import Papers.WP.Proof.Probability.JointFiniteMeasureIntegral

/-! Pass the literal finite sphere law through the actual distance and area
units during the intermediate-size argument of Theorem 21.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology ENNReal NNReal unitInterval UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian

private def intermediateRescaleOfClass (p : (Ioi (0 : ℝ) × ℝ≥0) × CompactGHP) : CompactGHP :=
  compactGHPRescale p.1.1.val p.1.1.property p.1.2 p.2

private theorem continuous_intermediateRescaleOfClass : Continuous intermediateRescaleOfClass := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  apply continuous_iff_continuousAt.mpr
  intro z
  exact compact_ghp_rescale_tendsto (𝓝 z) Prod.snd z.2 (fun p => p.1.1.val)
    (fun p => p.1.1.property) (fun p => p.1.2) z.1.1.val z.1.1.property z.1.2
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousAt
    (continuous_snd.comp continuous_fst).continuousAt continuousAt_snd

/-- Weak convergence of the whole actual finite compact laws is sufficient
for the intermediate change of distance and mass units, even if each law
was proved through a separate coupling. -/
theorem compact_ghp_law_rescale_of_weak
    {ι : Type*} (F : Filter ι) (μ : ι → ProbabilityMeasure CompactGHP)
    (ν : ProbabilityMeasure CompactGHP) (hμ : Tendsto μ F (𝓝 ν))
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (b : ι → ℝ≥0)
    (c : ℝ) (hc : 0 < c) (d : ℝ≥0)
    (hA : Tendsto a F (𝓝 c)) (hB : Tendsto b F (𝓝 d)) :
    Tendsto (fun i => (μ i).map (compactGHPRescale (a i) (ha i) (b i))) F
      (𝓝 (ν.map (compactGHPRescale c hc d))) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let _ : SecondCountableTopology CompactGHP := WP.V5.Local.DoubleSurface.compactGHP_secondCountable_proved
  let θ (i : ι) : Ioi (0 : ℝ) × ℝ≥0 := (⟨a i,ha i⟩,b i)
  let θ₀ : Ioi (0 : ℝ) × ℝ≥0 := (⟨c,hc⟩,d)
  have hθ : Tendsto θ F (𝓝 θ₀) := (tendsto_subtype_rng.mpr hA).prodMk_nhds hB
  have hD : Tendsto (fun i => diracProba (θ i)) F (𝓝 (diracProba θ₀)) :=
    continuous_diracProba.continuousAt.tendsto.comp hθ
  have hProd := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hD.prodMk_nhds hμ)
  have hMap := (ProbabilityMeasure.continuous_map continuous_intermediateRescaleOfClass).continuousAt.tendsto.comp hProd
  have he (p : Ioi (0 : ℝ) × ℝ≥0) (U : ProbabilityMeasure CompactGHP) :
      ((diracProba p).prod U).map intermediateRescaleOfClass = U.map
        (compactGHPRescale p.1.val p.1.property p.2) := by
    apply Subtype.ext
    change (((diracProba p).prod U).map intermediateRescaleOfClass).toMeasure =
      (U.map (compactGHPRescale p.1.val p.1.property p.2)).toMeasure
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    change ((Measure.dirac p).prod U.toMeasure).map intermediateRescaleOfClass = _
    rw [Measure.dirac_prod,Measure.map_map continuous_intermediateRescaleOfClass.measurable measurable_prodMk_left]
    rfl
  change Tendsto (fun i => ((diracProba (θ i)).prod (μ i)).map intermediateRescaleOfClass) F
    (𝓝 (((diracProba θ₀).prod ν).map intermediateRescaleOfClass)) at hMap
  simpa only [he] using hMap

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

local instance intermediateWeakLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance intermediateWeakLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- At the actual intermediate genus-zero surfaces, weak convergence of
(Y.13) suffices to obtain the literal scaled law in Theorem 21.1.
The original scale change and the original physical mass determine the
same Brownian normalization, including the fourth power of its scale. -/
theorem original_intermediate_wp_ghp_law_of_finite_weak_law
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ProbabilityMeasure (LifetimeLabelPaths × unitInterval))
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hScale : Tendsto L atTop atTop)
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w)))
    (root : ∀ n, Ω n → ℍ) (hRoot : ∀ n, Measurable (root n))
    [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hFinite : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (hSphere : ∀ n w, geometricGenus (l n w).group (hFinite n w) = 0)
    (hCusps : ∀ n w, Fintype.card (ParabolicCuspClass (l n w).group) = intermediateSize R α (L n) + 1) :
    let o n w := OrbitSurface.projection (l n w).group (root n w)
    let m n := intermediateSize R α (L n)
    let d n := (m n : ℝ) ^ (1 / 4 : ℝ)
    let hd n : 0 < d n := Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (div_pos (mul_pos hR (hL n)) hα) 4))) _
    let X n w := toCompactGHP (originalSphereScaledTrimPointedMeasured
      (l n w).group (o n w) (hFinite n w) (d n)⁻¹ (inv_pos.mpr (hd n)))
    let C (p : LifetimeLabelPaths × unitInterval) := toCompactGHP
      (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)
    let Y n w := toCompactGHP (scaledIntermediateTrimPointedMeasured
      (l n w).group (o n w) (hFinite n w) (L n) (hL n))
    let hX (n : ℕ) : Measurable (X n) :=
      measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n) (l n)
        (root n) (hRoot n) (hFinite n) (d n)⁻¹ (inv_pos.mpr (hd n))
    let U n : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
    Tendsto U atTop (𝓝 (S.map C)) →
    ∃ hY : ∀ n, Measurable (Y n),
      let V (n : ℕ) : ProbabilityMeasure CompactGHP :=
        ⟨(P n).map (Y n), (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).mpr inferInstance⟩
      Tendsto V atTop (𝓝 (S.map (fun p => toCompactGHP (scaleCompact
        (originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2) (R / α * cWP)
        (mul_pos (div_pos hR hα) actual_cWP_pos) ((cWP * R / α) ^ 4).toNNReal)))) := by
  intro o m d hd X C Y hX U hWeak
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let a n := d n / L n
  have ha n : 0 < a n := div_pos (hd n) (hL n)
  let b n := (2 * Real.pi * ((m n : ℝ) - 1) / (vWP * (L n) ^ 4)).toNNReal
  have hNorm := actual_intermediate_distance_and_area_normalization R α hR hα
  have hATendsto : Tendsto a atTop (𝓝 (R / α)) := hNorm.1.comp hScale
  have hBTendsto : Tendsto b atTop (𝓝 ((cWP * R / α) ^ 4).toNNReal) :=
    continuous_real_toNNReal.continuousAt.tendsto.comp (hNorm.2.comp hScale)
  have he n : Y n = compactGHPRescale (a n) (ha n) (b n) ∘ X n := by
    funext w
    exact actual_intermediate_wp_ghp_rescaling (l n w).group (o n w) (hFinite n w) R α (L n)
      hR hα (hL n) (hSphere n w) (hCusps n w)
  have hY n : Measurable (Y n) := by
    rw [he n]
    exact (compact_ghp_rescale_lipschitz (a n) (ha n) (b n)).continuous.measurable.comp (hX n)
  refine ⟨hY,?_⟩
  have hT := compact_ghp_law_rescale_of_weak atTop U (S.map C) hWeak a ha b (R / α)
    (div_pos hR hα) ((cWP * R / α) ^ 4).toNNReal hATendsto hBTendsto
  let F := compactGHPRescale (R / α) (div_pos hR hα) ((cWP * R / α) ^ 4).toNNReal
  have hC : Measurable C := measurable_originalMeasuredSphereLimitAt cWP actual_cWP_pos
  have hF : Measurable F := (compact_ghp_rescale_lipschitz _ _ _).continuous.measurable
  let C₀ := fun p : LifetimeLabelPaths × unitInterval => toCompactGHP (scaleCompact
    (originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2) (R / α * cWP)
    (mul_pos (div_pos hR hα) actual_cWP_pos) ((cWP * R / α) ^ 4).toNNReal)
  have hFC : F ∘ C = C₀ := by
    funext p
    exact compact_ghp_rescale_original_brownian_sphere (R / α) cWP (div_pos hR hα)
      actual_cWP_pos ((cWP * R / α) ^ 4).toNNReal p.1 p.2
  have hTarget : (S.map C).map F = S.map C₀ := by
    apply Subtype.ext
    change ((S.map C).map F).toMeasure = (S.map C₀).toMeasure
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map hF hC,hFC]
  rw [hTarget] at hT
  refine hT.congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  change ((U n).map (compactGHPRescale (a n) (ha n) (b n))).toMeasure = (P n).map (Y n)
  rw [ProbabilityMeasure.toMeasure_map]
  change ((P n).map (X n)).map (compactGHPRescale (a n) (ha n) (b n)) = (P n).map (Y n)
  rw [Measure.map_map (compact_ghp_rescale_lipschitz _ _ _).continuous.measurable (hX n),he n]

end WP.V5.Brownian
