import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBallTV
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation
import Papers.WP.Proof.Local.DoublyPointedSurface.Countability
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The same original exact filled coupling gives local measured GHP weak
convergence of the actual original old-area marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
universe u v w
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology UpperHalfPlane ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.MeasuredGeometry.CompactGlobal
open WP.External WP.External.HyperbolicPacking WP.V5.Stage1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

/-- Equal physical compact radius observations control the distance of the
actual whole proper GHP classes by the two truncation tails. -/
theorem localGHPDistance_le_of_equal_compactBallGHP (X Y : ProperPointedMeasured)
    (r : ℝ≥0) (h : compactBallGHP X r = compactBallGHP Y r) :
    localGHPDistance (toProperGHP X) (toProperGHP Y) ≤ 2 * Real.exp (- (r : ℝ)) := by
  let : MetricSpace ProperGHP := properClassMetric
  have hm : toProperGHP (X.closedBall r).toProper = toProperGHP (Y.closedBall r).toProper :=
    congrArg WP.V5.MeasuredGeometry.CompactProper.compactToProperClass h
  change dist (toProperGHP X) (toProperGHP Y) ≤ _
  calc
    _ ≤ dist (toProperGHP X) (toProperGHP (X.closedBall r).toProper) +
        dist (toProperGHP (X.closedBall r).toProper) (toProperGHP Y) := dist_triangle _ _ _
    _ ≤ _ := by
      rw [hm,dist_comm (toProperGHP (Y.closedBall r).toProper)]
      rw [show toProperGHP (Y.closedBall r).toProper = toProperGHP (X.closedBall r).toProper from hm.symm]
      rw [show dist (toProperGHP X) (toProperGHP (X.closedBall r).toProper) =
        localGHP X (X.closedBall r).toProper from ProperZero.properGHP_representative_inf_eq _ _]
      have hY : dist (toProperGHP Y) (toProperGHP (X.closedBall r).toProper) =
          localGHP Y (Y.closedBall r).toProper := by
        rw [hm]
        exact ProperZero.properGHP_representative_inf_eq _ _
      rw [hY,two_mul]
      exact add_le_add (ProperTruncation.localGHP_ball_truncation_proved X r).1
        (ProperTruncation.localGHP_ball_truncation_proved Y r).1

private theorem levyProkhorovDist_le_of_small_exception {A B : Type*}
    [MeasurableSpace A] [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    (Q : Measure A) {f g : A → B} (hf : Measurable f) (hg : Measurable g)
    (E : Set A) {δ : ℝ} (hδ : 0 ≤ δ) (hE : Q E ≤ ENNReal.ofReal δ)
    (hDist : ∀ᵐ a ∂Q, a ∉ E → dist (f a) (g a) ≤ δ) :
    levyProkhorovDist (Q.map f) (Q.map g) ≤ δ := by
  apply ENNReal.toReal_le_of_le_ofReal hδ
  apply levyProkhorovEDist_le_of_forall
  intro ε U hε hεtop hU
  have hDist' : δ < ε.toReal := by
    apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.bot_lt.ne' hεtop.ne)).mp
    rwa [ENNReal.ofReal_toReal hεtop.ne]
  have hThick : MeasurableSet (thickening ε.toReal U) := isOpen_thickening.measurableSet
  rw [Measure.map_apply hf hU,Measure.map_apply hg hU,
    Measure.map_apply hf hThick,Measure.map_apply hg hThick]
  constructor
  · apply le_trans ?_ ((measure_union_le _ _).trans (add_le_add le_rfl (hE.trans hε.le)))
    apply measure_mono_ae
    filter_upwards [hDist] with a ha hi
    by_cases h : a ∈ E
    · exact Or.inr h
    · exact Or.inl (mem_thickening_iff.mpr ⟨f a,hi,by
        rw [dist_comm]
        exact (ha h).trans_lt hDist'⟩)
  · apply le_trans ?_ ((measure_union_le _ _).trans (add_le_add le_rfl (hE.trans hε.le)))
    apply measure_mono_ae
    filter_upwards [hDist] with a ha hi
    by_cases h : a ∈ E
    · exact Or.inr h
    · exact Or.inl (mem_thickening_iff.mpr ⟨g a,hi,(ha h).trans_lt hDist'⟩)

local instance filledWeakLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance filledWeakLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H}
  {hcomplete : CompleteAmbient M}

/-- Weak convergence of the two original filled-area-measured geometries
at their original old-area marks, subject to the sole pending polygon
distance identification. Tests are all bounded continuous functions. -/
theorem actual_wp_qstar_filled_old_mark_weak_of_polygon_reverse (anchors : ℕ → ℍ)
    (hReverse : ∀ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z w : ℍ),
      groupCountablePolygonCost Γ l anchors z w ≤ intrinsicEDist (groupActualWeight l.group)
        (oldCompactProjection Γ l z) (oldCompactProjection Γ l w)) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hcomplete)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∀ f : ProperGHP →ᵇ ℝ,
            Tendsto (fun k : ℕ => ∫ x, f x ∂(finiteFilledClassLaw F (k+1))) atTop
              (𝓝 (∫ x, f x ∂(nativeFilledClassLaw A S))) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_qstar_filled_balls_raw_coupling
    (G := G) (H := H) (M := M) (hcomplete := hcomplete)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hB Z hZ hScale f
  obtain ⟨hFinite,hNative⟩ :=
    measurable_actual_filled_source_classes_of_polygon_reverse C F A anchors hReverse
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hScale
  let : MetricSpace ProperGHP := properClassMetric
  let : SecondCountableTopology ProperGHP := WP.V5.Local.DoubleSurface.properGHP_secondCountable
  let := nativeFilledClassLaw_probability A S hEscape hNative
  let μ (k : ℕ) : ProbabilityMeasure ProperGHP :=
    ⟨finiteFilledClassLaw F (k+1),finiteFilledClassLaw_probability F (k+1) (by omega) hFinite⟩
  let ν : ProbabilityMeasure ProperGHP := ⟨nativeFilledClassLaw A S,inferInstance⟩
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ProperGHP)
  have hLim : Tendsto (fun k => e (μ k)) atTop (𝓝 (e ν)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hExp : Tendsto (fun n : ℕ => 2 * Real.exp (- (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 2
    obtain ⟨r,hr⟩ := (hExp.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨Q,E,hQ,hE,hGood⟩ :=
      hCouple C F A B hs W D S ΩB νB BB hB Z hZ hScale r (ε/2) (half_pos hε)
    filter_upwards [hGood] with k hk
    let M := supportedJoinedLaw (Q k)
    have hPush : M.map supportedJoinedInclusion = Q k :=
      supportedJoinedInclusion_map_eq (Q k) (k+1) (by omega) S hEscape (hQ k).2.1 (hQ k).2.2.1
    let Fp (p : SupportedJoined) := toProperGHP (finiteMarkedFilledPointed F (supportedJoinedFiniteMark p))
    let Ap (p : SupportedJoined) := toProperGHP (nativeFilledPointed A (supportedJoinedNativeMark p))
    have hFp : Measurable Fp := hFinite.comp measurable_supportedJoinedFiniteMark
    have hAp : Measurable Ap := hNative.comp measurable_supportedJoinedNativeMark
    let U := supportedJoinedInclusion ⁻¹' E k
    have hMU : M U = Q k (E k) := by
      rw [← Measure.map_apply supportedJoinedInclusion_measurableEmbedding.measurable (hE k),hPush]
    have hRaw := hk.2
    rw [← hPush] at hRaw
    have hDist : ∀ᵐ p ∂M, p ∉ U → dist (Fp p) (Ap p) ≤ ε/2 := by
      filter_upwards [ae_of_ae_map supportedJoinedInclusion_measurableEmbedding.measurable.aemeasurable hRaw] with p hp hu
      obtain ⟨hq,d,hd,hSupp,h⟩ := hp hu
      have hd' : d = p.val.2.1 := (Sum.inr.inj hd).symm
      subst d
      exact (localGHPDistance_le_of_equal_compactBallGHP
        (finiteMarkedFilledPointed F (supportedJoinedFiniteMark p))
        (nativeFilledPointed A (supportedJoinedNativeMark p)) r h).trans
          (by simpa only [NNReal.coe_natCast] using hr.le)
    have hb := levyProkhorovDist_le_of_small_exception M hFp hAp U (half_pos hε).le (hMU ▸ hk.1) hDist
    change levyProkhorovDist (μ k).toMeasure ν.toMeasure < ε
    have hm₁ : M.map Fp = finiteFilledClassLaw F (k+1) := by
      change M.map ((fun q : StrictMarkedCode => toProperGHP (finiteMarkedFilledPointed F q)) ∘
        supportedJoinedFiniteMark) = _
      rw [← Measure.map_map hFinite measurable_supportedJoinedFiniteMark,
        supportedJoinedLaw_finiteMark (Q k) (k+1) (by omega) S hEscape (hQ k).2.1 (hQ k).2.2.1]
      rfl
    have hm₂ : M.map Ap = nativeFilledClassLaw A S := by
      change M.map ((fun q : SupportedSeed => toProperGHP (nativeFilledPointed A q)) ∘
        supportedJoinedNativeMark) = _
      rw [← Measure.map_map hNative measurable_supportedJoinedNativeMark,
        supportedJoinedLaw_nativeMark (Q k) (k+1) (by omega) S hEscape (hQ k).2.1 (hQ k).2.2.1]
      rfl
    rw [hm₁,hm₂] at hb
    exact hb.trans_lt (half_lt_self hε)
  have hWeak : Tendsto μ atTop (𝓝 ν) := by
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
      (e.symm.continuous.tendsto (e ν)).comp hLim
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp hWeak

end WP.V5.Brownian.BC.WPQStarClassCoupling
