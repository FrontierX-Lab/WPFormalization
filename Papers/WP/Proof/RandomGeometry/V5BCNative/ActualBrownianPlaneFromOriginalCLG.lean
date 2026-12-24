import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneTheorem
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourRootGeodesic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteMatrixReroot

/-! The original CLG paths supply the radial geodesicity used in the paper's
four common-source limits. Both finite endpoint labels are read at the same
original plane time, and the resulting closed finite contour has radial
geodesics at its actual volume root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open WP.V5.Brownian.TangentCoding

private theorem measurableSet_clg_finite_label_closed : MeasurableSet
    {w : LifetimeLabelPaths | w.2 0 = w.2 1} := by
  exact (isClosed_eq ((continuous_eval_const 0).comp continuous_snd)
    ((continuous_eval_const 1).comp continuous_snd)).measurableSet

private theorem clg_finite_label_closed_mass (μS : Measure LifetimeLabelPaths)
    (μP : Measure NonnegativeProperPlanePaths)
    (r Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (ε : ℝ≥0)
    (h : CLGLocalizedPathPair μS μP r Λ hΛ ε) :
    1 - (ε : ℝ≥0∞) ≤ μS {w | w.2 0 = w.2 1} := by
  obtain ⟨Q,_hQ,hS,_hP,A,B,hA,hAB,hB,hMass⟩ := h
  rw [← hS, Measure.map_apply measurable_fst measurableSet_clg_finite_label_closed]
  refine hMass.trans (measure_mono ?_)
  rintro x ⟨_,_,_,_,hLabel,_⟩
  let T := (Λ : ℝ)^4
  have hT : 0 < T := pow_pos hΛ _
  have hAT : A < T := hAB.trans_le hB
  have h₀ := hLabel 0 (Or.inl ⟨le_rfl,hA⟩)
  have h₁ := hLabel T (Or.inr ⟨hB,le_rfl⟩)
  change dilatedPath T Λ x.1.2 0 = x.2.val.val.2 (WP.V5.Brownian.tangentTime T A 0) at h₀
  change dilatedPath T Λ x.1.2 T = x.2.val.val.2 (WP.V5.Brownian.tangentTime T A T) at h₁
  simp only [WP.V5.Brownian.tangentTime,ite_eq_left hA,dilatedPath,zero_div] at h₀
  simp only [WP.V5.Brownian.tangentTime,ite_eq_right hAT.not_ge,sub_self,dilatedPath,div_self hT.ne'] at h₁
  exact mul_left_cancel₀ hΛ.ne' (h₀.trans h₁.symm)

/-- A legal CLG localized coupling uses the same two endpoint labels on the
actual unit contour path. The marginal property survives all errors to zero. -/
theorem actual_unit_label_loop_ae_of_clg_source (μS : ProbabilityMeasure LifetimeLabelPaths)
    (μP : Measure NonnegativeProperPlanePaths)
    (hSource : ∀ ε : ℝ≥0, 0 < ε → ∃ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)),
      CLGLocalizedPathPair μS.toMeasure μP 1 Λ hΛ ε) :
    ∀ᵐ w ∂μS.toMeasure, w.2 0 = w.2 1 := by
  change {w : LifetimeLabelPaths | w.2 0 = w.2 1} ∈ ae μS.toMeasure
  apply (mem_ae_iff_prob_eq_one measurableSet_clg_finite_label_closed).mpr
  apply le_antisymm prob_le_one
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨Λ,hΛ,h⟩ := hSource ε hε
  exact tsub_le_iff_right.mp (clg_finite_label_closed_mass _ _ 1 Λ hΛ ε h)

end WP.V5.Brownian.BC.WPQStarClassCoupling

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open MeasureTheory Set WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction WP.V5.Brownian.AnalyticClosure
open scoped unitInterval NNReal ENNReal

/-- In the same original source used in Theorem 21.1, the actual volume
root of the unit contour sphere is geodesic almost surely. This uses only
the actual CLG localized path input already appearing in that theorem. -/
theorem actual_unitSphere_root_geodesic_ae_of_CLG_source
    (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hSource : ∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
        let tangentScale := ((r : ℝ) / α * cWP).toNNReal
        let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
          (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
        CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) :
    ∀ᵐ w ∂(μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)).toMeasure,
      RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured := by
  have hLoop := actual_unit_label_loop_ae_of_clg_source μS μP.toMeasure (by
    intro ε hε
    obtain ⟨τ,hτ,hAll⟩ := hSource 1 zero_lt_one ε hε
    let α := τ/2
    have hα : 0 < α := by dsimp [α]; positivity
    have hατ : α < τ := by
      exact_mod_cast (half_lt_self (NNReal.coe_pos.mpr hτ))
    let Λ := (((1:ℝ) : ℝ) / (α : ℝ) * cWP).toNNReal
    have hΛ : 0 < (Λ : ℝ) := Real.toNNReal_pos.mpr
      (mul_pos (div_pos zero_lt_one (NNReal.coe_pos.mpr hα)) actual_cWP_pos)
    exact ⟨Λ,hΛ,hAll α hα hατ⟩)
  have hS : MeasurableSet {w : LifetimeLabelPaths × I | w.1.2 0 = w.1.2 1} :=
    measurableSet_clg_finite_label_closed.preimage measurable_fst
  have hPair : ∀ᵐ w ∂μS.toMeasure.prod (volume : Measure I), w.1.2 0 = w.1.2 1 :=
    (Measure.ae_prod_iff_ae_ae hS).mpr (hLoop.mono fun _ hw => ae_of_all _ (fun _ => hw))
  exact hPair.mono fun w hw => actual_unit_contour_root_geodesic w.1 w.2 hw.symm

end WP.V5.Brownian.BC.WPQStarClassCoupling




noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

universe u v w
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction
open WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The original common-source Theorem 21.1, including both infinite
local limits and both finite mesoscopic limits. Radial geodesicity of
the actual volume-rooted contour sphere follows from the same CLG source. -/
theorem actual_Theorem21_1_of_original_BC_CLG_sources :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        ∀ (ΩF : ℕ → Type) [∀ n, MeasurableSpace (ΩF n)]
          (PF : ∀ n, Measure (ΩF n)) [∀ n, IsProbabilityMeasure (PF n)]
          (tree : ∀ n, ΩF n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
        (∀ n > 0, (PF n).map (tree n) = strictFiniteBCTreeLaw n) →
        StrictFiniteBCContourLeafInputs F μS ΩF PF tree hTree →
        ∃ (hLift : NativeSeedLiftExists A)
          (hProjected : ∀ L : Ioi (0:ℝ), IsProbabilityMeasure
            (nativeScaledProjectedProperLawOfExistence A hLift S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
              ((vWP*(L:ℝ)^4)⁻¹).toNNReal))
          (hRaw : ∀ L : Ioi (0:ℝ), IsProbabilityMeasure
            (nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
              ((vWP*(L:ℝ)^4)⁻¹).toNNReal)),
        let projectedInfinite (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLawOfExistence A hLift S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
            ((vWP*(L:ℝ)^4)⁻¹).toNNReal,hProjected L⟩
        let rawInfinite (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGP :=
          ⟨nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
            ((vWP*(L:ℝ)^4)⁻¹).toNNReal,hRaw L⟩
        let planeGHP : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
        let planeGP : ProbabilityMeasure ProperGP := μP.map (fun w => toProperGP (labelledPlane w.val))
        Tendsto projectedInfinite atTop (𝓝 planeGHP) ∧ Tendsto rawInfinite atTop (𝓝 planeGP) ∧
          (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
            Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
            let projectedFinite (n : ℕ) : ProbabilityMeasure ProperGHP :=
              ⟨finiteScaledProjectedProperLaw F (n+1) (L n)⁻¹
                (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
                finiteScaledProjectedProperLaw_probability F (n+1) (by omega) _ _ _⟩
            let rawFinite (n : ℕ) : ProbabilityMeasure ProperGP :=
              ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
                (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
                finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
            Tendsto projectedFinite atTop (𝓝 planeGHP) ∧ Tendsto rawFinite atTop (𝓝 planeGP)) := by
  obtain ⟨spineScale,hScale,hLimits⟩ :=
    actual_Theorem21_1_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath μS μP S₀ P₀
    hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw hFiniteSource
  have hGeo := actual_unitSphere_root_geodesic_ae_of_CLG_source μS μP hTangent
  exact hLimits C F A B hs W D S ΩB νB BB hBB Z hZ hPath μS μP
    hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource

/-- The four original common-source limits, with the published finite
marked distance-matrix identity in place of a whole-carrier empirical law.
The empirical carrier law and radial geodesicity are derived on the same
actual Brownian sphere marginal. -/
theorem actual_Theorem21_1_of_original_finite_marked_sources :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        OriginalFiniteRerootMatrices μS.toMeasure →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        ∀ (ΩF : ℕ → Type) [∀ n, MeasurableSpace (ΩF n)]
          (PF : ∀ n, Measure (ΩF n)) [∀ n, IsProbabilityMeasure (PF n)]
          (tree : ∀ n, ΩF n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
        (∀ n > 0, (PF n).map (tree n) = strictFiniteBCTreeLaw n) →
        StrictFiniteBCContourLeafInputs F μS ΩF PF tree hTree →
        ∃ (hLift : NativeSeedLiftExists A)
          (hProjected : ∀ L : Ioi (0:ℝ), IsProbabilityMeasure
            (nativeScaledProjectedProperLawOfExistence A hLift S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
              ((vWP*(L:ℝ)^4)⁻¹).toNNReal))
          (hRaw : ∀ L : Ioi (0:ℝ), IsProbabilityMeasure
            (nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
              ((vWP*(L:ℝ)^4)⁻¹).toNNReal)),
        let projectedInfinite (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLawOfExistence A hLift S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
            ((vWP*(L:ℝ)^4)⁻¹).toNNReal,hProjected L⟩
        let rawInfinite (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGP :=
          ⟨nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
            ((vWP*(L:ℝ)^4)⁻¹).toNNReal,hRaw L⟩
        let planeGHP : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
        let planeGP : ProbabilityMeasure ProperGP := μP.map (fun w => toProperGP (labelledPlane w.val))
        Tendsto projectedInfinite atTop (𝓝 planeGHP) ∧ Tendsto rawInfinite atTop (𝓝 planeGP) ∧
          (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
            Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
            let projectedFinite (n : ℕ) : ProbabilityMeasure ProperGHP :=
              ⟨finiteScaledProjectedProperLaw F (n+1) (L n)⁻¹
                (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
                finiteScaledProjectedProperLaw_probability F (n+1) (by omega) _ _ _⟩
            let rawFinite (n : ℕ) : ProbabilityMeasure ProperGP :=
              ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
                (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
                finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
            Tendsto projectedFinite atTop (𝓝 planeGHP) ∧ Tendsto rawFinite atTop (𝓝 planeGP)) := by
  obtain ⟨spineScale,hScale,hLimits⟩ :=
    actual_Theorem21_1_of_original_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath μS μP
    hMatrices hTangent ΩF _ PF _ tree hTree hTreeLaw hFiniteSource
  have hMarks := original_empirical_reroot_of_finite_distance_matrices μS.toMeasure hMatrices
  exact hLimits C F A B hs W D S ΩB νB BB hBB Z hZ hPath μS μP
    hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource

end WP.V5.Brownian.BC.WPQStarClassCoupling
