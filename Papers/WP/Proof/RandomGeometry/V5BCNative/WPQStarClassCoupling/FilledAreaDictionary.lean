import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedSupportLaws
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledAreaKernel
import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootMeasurability

/-! The finite marked law in the local-limit theorem is exactly the old
root law in Appendix N.5 on the same filled WP spheres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open MeasureTheory Set Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology BoundedContinuousFunction

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common FiniteWPAreaLaw WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Stage1
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.External WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

private theorem normalized_oldFilledRootKernel_eq
    (Q : QuotientClassicalGeometry) (W : ClassicalWPSource B) {n : ℕ} (hs : WP.Stable 0 n)
    (X : G.Moduli 0 n (fun _ => 0)) :
    (ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)))⁻¹ •
      oldFilledRootKernel W hs (wpFilledProperGHPObservation W hs) X =
    groupOldRootFilledLaw (B.group 0 n hs X) := by
  let Γ := B.group 0 n hs X
  let C := (W.typeData 0 n hs).sourceCusps X
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let l := CoherentLift.classicalLift (Deck Γ) Γ.property.2
  let := C.discrete
  let := C.free
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := by
    let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    exact CoherentLift.lift_free (Deck Γ) l
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  let f := wpFilledProperGHPObservation W hs X
  let g := groupOldRootFilledClass Γ l
  have hf : Measurable f := measurable_wpFilledProperGHPObservation W hs X
  have hg : Measurable g := measurable_groupOldRootFilledClass Γ l
  have hOld := (continuous_oldPoint C.lift.group).measurable
  have hArea := actual_lift_area_preserving Γ C.lift
  have hfun : f ∘ oldPoint C.lift.group = g ∘ liftForward Γ C.lift := by
    funext x
    obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective C.lift.group x
    rw [Function.comp_apply,Function.comp_apply,liftForward_projection]
    change f (oldPoint C.lift.group (WP.Geometry.HyperbolicModel.OrbitSurface.projection
      C.lift.group z)) = groupOldRootFilledClass Γ l (projection Γ z)
    rw [groupOldRootFilledClass_projection]
    let p := oldCompactProjection Γ C.lift z
    change toProperGHP (sourcePointed C p) = toProperGHP (groupFilledAt Γ l z)
    refine ((ProperZero.proper_quotient_relation_bridges
      (groupPointed C.lift.group p) (sourcePointed C p)).1.mpr
      (groupPointed_finite_measuredIsometry C p)).symm.trans ?_
    exact group_filled_class_eq_of_native_old_class_eq Q Γ Γ C.lift l z z rfl
  have hMass : area Γ univ = ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)) := by
    rw [B.actualArea]
    congr 1
    push_cast
    ring
  change (ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)))⁻¹ • (oldFilledMeasure C).map f =
    (WP.V5.Local.Representation.areaRootLaw Γ).map g
  rw [oldFilledMeasure,Measure.map_map hf hOld,hfun,← Measure.map_map hg hArea.measurable,
    hArea.map_eq,WP.V5.Local.Representation.areaRootLaw,Measure.map_smul _ hg.aemeasurable,hMass]

/-- Exact normalized old-area root law on the finite WP cusp fillings,
using the actual finite WP/EP dictionary already required by the BC law. -/
theorem actual_wp_old_filled_root_law_eq_finiteFilledClassLaw
    (Q : QuotientClassicalGeometry) (W : ClassicalWPSource B)
    {N : ℕ} (hN : 0 < N) (hs : WP.Stable 0 (N+2)) (F : ClassicalFiniteGeometrySource)
    (D : ClassicalFiniteWPDictionary B N hs (W.typeData 0 (N+2) hs) F) :
    oldFilledRootLaw W hs (wpFilledProperGHPObservation W hs) = finiteFilledClassLaw F N := by
  let μ := wpProbability G 0 (N+2)
  let K := oldFilledRootKernel W hs (wpFilledProperGHPObservation W hs)
  let L := finiteOldFilledKernel F
  have hK : Measurable K := (measurable_wp_filled_root_kernels W hs Q).1
  have hL : Measurable L := measurable_finiteOldFilledKernel Q F
  have he : (fun X => (ENNReal.ofReal (2*Real.pi*(((N+2:ℕ):ℝ)-2)))⁻¹ • K X)
      =ᵐ[μ] (fun X => L (D.encode X).1) := by
    have hgeo := Measure.ae_smul_measure D.geometry_ae
      ((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ : ℝ≥0∞)
    filter_upwards [hgeo] with X hX
    obtain ⟨ht,_hCount,a,hConn,_hLabel⟩ := hX
    let Γ := B.group 0 (N+2) hs X
    let Δ := (finiteCofiniteGroup F ⟨(D.encode X).1,ht⟩).val
    have hmap : Γ.val.group.map (MulAut.conj a).toMonoidHom = Δ.val.group := by
      ext g
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact (hConn b).mp hb
      · intro hg
        refine ⟨a⁻¹*g*a,?_,?_⟩
        · apply (hConn _).mpr
          have he : a*(a⁻¹*g*a)*a⁻¹ = g := by group
          rwa [he]
        · change a*(a⁻¹*g*a)*a⁻¹ = g
          group
    change (ENNReal.ofReal (2*Real.pi*(((N+2:ℕ):ℝ)-2)))⁻¹ • K X = finiteOldFilledKernel F _
    rw [finiteOldFilledKernel,dite_eq_left ht,normalized_oldFilledRootKernel_eq Q W hs X]
    exact groupOldRootFilledLaw_conjugate Q Γ Δ a hmap
  change (ENNReal.ofReal (2*Real.pi*(((N+2:ℕ):ℝ)-2)))⁻¹ • μ.bind K = _
  rw [finiteFilledClassLaw_eq_bind Q F N hN]
  calc
    _ = μ.bind (fun X => (ENNReal.ofReal (2*Real.pi*(((N+2:ℕ):ℝ)-2)))⁻¹ • K X) := by
      let b := (ENNReal.ofReal (2*Real.pi*(((N+2:ℕ):ℝ)-2)))⁻¹
      have hB : b ≠ ⊤ := by
        apply ENNReal.inv_ne_top.mpr
        apply (ENNReal.ofReal_pos.mpr _).ne'
        have hn : 0 < (N : ℝ) := by exact_mod_cast hN
        exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by push_cast; linarith)
      have hScale : Measurable (fun X => b • K X) := by
        apply Measure.measurable_of_measurable_coe
        intro t ht
        change Measurable (fun X => (b • K X) t)
        simp_rw [Measure.smul_apply,smul_eq_mul]
        exact (measurable_const (a := b)).mul ((Measure.measurable_coe ht).comp hK)
      apply Measure.ext
      intro s hs'
      rw [Measure.smul_apply,Measure.bind_apply hs' hK.aemeasurable,
        Measure.bind_apply hs' hScale.aemeasurable]
      simp_rw [Measure.smul_apply,smul_eq_mul]
      exact (lintegral_const_mul' _ _ hB).symm
    _ = μ.bind (fun X => L (D.encode X).1) := Measure.bind_congr_right he
    _ = (μ.map (fun X => (D.encode X).1)).bind L := by
      unfold Measure.bind
      have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
      rw [Measure.map_map hL hm]
      rfl
    _ = _ := by rw [D.normalized_tree_law]

open VertexRoot InfiniteAreaClassLaw WP.Probability.SpineClassicalProposal
open WP.V5.MeasuredGeometry.CompactGlobal

/-- At each fixed filled radius, the probability on actual old-area
rooted WP spheres tends in total variation to the actual filled BC law. -/
theorem actual_wp_qstar_filled_old_root_ball_tv :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∀ R₀ : ℝ≥0, Tendsto (fun k : ℕ => WP.V5.Local.Factorial.totalVariationDistance
            ((oldFilledRootLaw W (hs k) (wpFilledProperGHPObservation W (hs k))).map
              (fun x => measuredBall x R₀))
            ((nativeFilledClassLaw R S).map (fun x => measuredBall x R₀))) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hConv⟩ := actual_wp_qstar_filled_ball_tv (G := G) (H := H) (M := A)
    (hcomplete := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D S ΩB _ νB _ BB hBM Z hZ hScale R₀
  have hEq (k : ℕ) := actual_wp_old_filled_root_law_eq_finiteFilledClassLaw
    Q W (N := k+1) (by omega) (hs k) F (D k)
  simp_rw [hEq]
  exact hConv Q F R B hs (fun k => W.typeData 0 (k+3) (hs k)) D S ΩB νB BB hBM Z hZ hScale R₀

/-- The old-area root probabilities in the N.5 comparison converge weakly
to the genuine original filled native BC law. -/
theorem actual_wp_qstar_filled_old_root_probability_weak :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∃ ν : ProbabilityMeasure ProperGHP, (ν : Measure ProperGHP) = nativeFilledClassLaw R S ∧
            Tendsto (wpOldRootProbability W hs (fun k => wpFilledProperGHPObservation W (hs k))
              (fun k => measurable_wpFilledProperGHPObservation W (hs k))
              (fun k => (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable))
              atTop (𝓝 ν) := by
  obtain ⟨σ,hσ,hConv⟩ := actual_wp_qstar_filled_old_mark_weak (G := G) (H := H) (M := A)
    (hcomplete := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D S ΩB _ νB _ BB hBM Z hZ hScale
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBM Z hZ hScale
  have hNative := (measurable_actual_filled_source_classes Q F R).2
  let : MetricSpace ProperGHP := properClassMetric
  let : SecondCountableTopology ProperGHP := WP.V5.Local.DoubleSurface.properGHP_secondCountable
  let := nativeFilledClassLaw_probability R S hEscape hNative
  let ν : ProbabilityMeasure ProperGHP := ⟨nativeFilledClassLaw R S,inferInstance⟩
  refine ⟨ν,rfl,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro f
  change Tendsto (fun k : ℕ => ∫ x, f x ∂oldFilledRootLaw W (hs k)
    (wpFilledProperGHPObservation W (hs k))) atTop (𝓝 (∫ x, f x ∂nativeFilledClassLaw R S))
  have hEq (k : ℕ) := actual_wp_old_filled_root_law_eq_finiteFilledClassLaw
    Q W (N := k+1) (by omega) (hs k) F (D k)
  simp_rw [hEq]
  exact hConv Q F R B hs (fun k => W.typeData 0 (k+3) (hs k)) D S ΩB νB BB hBM Z hZ hScale f

/-- The original filled seed, rooted at its own marked point. -/
def nativeFilledPointedWithLiftWitness (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) (d : SupportedSeed) : ProperPointedMeasured := by
  let Γ := seedNativeGroup R d
  let l := seedNativeLiftOfExistence R h d
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := by
    let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    exact CoherentLift.lift_free (Deck Γ) l
  exact groupPointed l.group (oldPoint l.group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (InfiniteGraftBorel.seedPoint d.val)))

/-- The original supported seed law on the same filled metric-area classes. -/
def nativeFilledClassLawWithLiftWitness (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) (S : ClassicalSpineSource halfType) : Measure ProperGHP :=
  (supportedSeedLaw S).map (fun d => toProperGHP (nativeFilledPointedWithLiftWitness R h d))

/-- Total variation on the same original old-root balls, with the
source metric dictionary produced by the proof. -/
theorem actual_wp_qstar_filled_old_root_ball_tv_with_metric_dictionary :
    ∃ h : SmoothCompactMetricTarget,
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∃ hLift : NativeSeedLiftExists R,
          ∀ R₀ : ℝ≥0, Tendsto (fun k : ℕ => WP.V5.Local.Factorial.totalVariationDistance
            ((oldFilledRootLaw W (hs k) (wpFilledProperGHPObservationWithMetricDictionary W (hs k) h)).map
              (fun x => measuredBall x R₀))
            ((nativeFilledClassLawWithLiftWitness R hLift S).map (fun x => measuredBall x R₀))) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, hTV⟩ := actual_wp_qstar_filled_old_root_ball_tv
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨Classical.smooth_compact_metric_dictionary, σ, hσ, ?_⟩
  intro Q F R B hs W D S ΩB _ νB _ BB hBM Z hZ hScale
  exact ⟨native_seed_lifts_exist R, hTV Q F R B hs W D S ΩB νB BB hBM Z hZ hScale⟩


/-- Weak convergence of the same original old-root probabilities, with
their metric and measurability produced by the proof. -/
theorem actual_wp_qstar_filled_old_root_probability_weak_with_metric_dictionary :
    ∃ h : SmoothCompactMetricTarget,
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          let read := fun k => wpFilledProperGHPObservationWithMetricDictionary W (hs k) h
          ∃ hRead : ∀ k, MeasurableFilledState W (hs k) (read k),
          ∃ hOldRead : ∀ k, AEMeasurable (oldFilledRootKernel W (hs k) (read k))
            (wpProbability G 0 (k+3)),
          ∃ hLift : NativeSeedLiftExists R,
          ∃ ν : ProbabilityMeasure ProperGHP, (ν : Measure ProperGHP) = nativeFilledClassLawWithLiftWitness R hLift S ∧
            Tendsto (wpOldRootProbability W hs read hRead hOldRead) atTop (𝓝 ν) := by
  obtain ⟨σ, hσ, hWeak⟩ := actual_wp_qstar_filled_old_root_probability_weak
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨Classical.smooth_compact_metric_dictionary, σ, hσ, ?_⟩
  intro Q F R B hs W D S ΩB _ νB _ BB hBM Z hZ hScale
  exact ⟨fun k => measurable_wpFilledProperGHPObservation W (hs k),
    fun k => (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable,
    native_seed_lifts_exist R, hWeak Q F R B hs W D S ΩB νB BB hBM Z hZ hScale⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
