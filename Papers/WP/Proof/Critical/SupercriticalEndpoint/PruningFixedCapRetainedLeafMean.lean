import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapWeightedTail
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapCensusMarginal

/-! The fixed-cuff route gives the original Q.7 leaf expectation with the
cubic score scale, on the same physical WP sample and the same geometry. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators Topology

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.LogCuspBudget
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps WP.V5.SourceCuspLabels

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)

/-- The original agreement on the actual source lift and physical singleton
waist, preserving both cusp sets and the uniqueness of their common size. -/
def PhysicalShortWaistTypeAgreementAtLift {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (β : Fin n ≃ ParabolicCuspClass l.group) (δ : ℝ) : Prop :=
  ∀ (γ : H.Primitive g n X) (hδ : H.length γ ≤ δ),
    ∃ (S₀ S₁ : Finset (Fin n)) (hγ : H.simple γ),
      let D := descriptor (A.model g n X) (AC.complete_domain g n X)
        l β (ambientSingletonWaistWindow A T AC X γ hγ δ hδ)
      H.planarSide γ = some S₀ ∧ S₀.card = S₁.card ∧ D.PlanarSide 0 S₁ ∧
        ∀ S : Finset (Fin n), D.PlanarSide 0 S → S₀.card = S.card

include MI

theorem original_retained_leaf_fixed_cuff_mean_le_uniform
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop,
      ∀ (d τ : ℝ), 0 ≤ d → d ≤ 1 → 0 ≤ τ →
      let n := n g
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W g n X).group)
        (hs : Stable g n), SourceLabelsAgreeAtLift A AC.complete_domain W (chosenAmbientWPLift W g n) β hs →
      ∃ Q : G.Moduli g n (fun _ => 0) → ℝ≥0∞,
        Measurable Q ∧
        (∫⁻ X, Q X ∂wpProbability G g n) ≤
          ENNReal.ofReal (C * (n : ℝ) * d * τ^3 * (denseEpsilon g n) ^ (-(3/2) : ℝ)) ∧
        ∀ (X : G.Moduli g n (fun _ => 0))
          (hAgree : PhysicalShortWaistTypeAgreementAtLift A T AC X (chosenAmbientWPLift W g n X) (β X) d)
          {r : ℕ} (o : T.Orbit g n r) (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ),
          let B := A.model g n X
          let hc := AC.complete_domain g n X
          let l := chosenAmbientWPLift W g n X
          letI hDisc : DiscreteTopology l.group := source_lift_discrete B.surface l
          letI hFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
          let D := T.cut o
          let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
          ∀ (p : Fin D.components → ℍ) (_ : ∀ c, p c ∈ cutOpen l.group F)
            (_ : ∀ c, sourceImage B hc l F (p c) =
              ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
            (U : Fin r → Finset (Fin D.components))
            (_ : ∀ i, D.IsSide i (U i)) (_ : ∀ i, D.SideGenus (U i) 0)
            (root : Fin D.components) (_ : ∀ i, root ∉ U i)
            (_ : ∀ i, 2 * (D.cuspSet (U i)).card < 2*g+n)
            (b : ℝ), 0 ≤ b → b ≤ (2 * Real.exp 1)⁻¹ → b ≤ Real.pi / 6 →
              d ≤ b / 4 → (∀ i, H.length (κ i) ≤ d) →
          let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) (actualTrimmedAmbient l.group F b)
          let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
          let c (e : Fin r) := conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
          (∑ i ∈ E, ENNReal.ofReal (c i) * ∑ j ∈ D.internalEdges (U i),
            ENNReal.ofReal ((mass j / mass i)^2 * (c j)⁻¹)) ≤ Q X := by
  obtain ⟨C,hC,hLeaf⟩ := original_retained_leaf_has_wp_weight_majorant A T AC Cuts N I hCap
  obtain ⟨K,hK,hOuter⟩ := retained_outer_type_census_mean_le_uniform T MI
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop 3,hOuter n hn] with g hg hMean
  intro d τ hd hd₁ hτ m β hs hβ
  obtain ⟨Q,hQ,hIntegral,hPoint⟩ := hLeaf hg d τ hd₁ β hs hβ
  refine ⟨Q,hQ,?_,hPoint⟩
  have hCensus := original_fixed_cap_census_count_lintegral A AC.complete_domain W N.slices β hs hβ T MI hg d
    (retainedOuterAttachmentWeight τ) (measurable_retainedOuterAttachmentWeight τ)
  change (∫⁻ X, (∑ a : ActualCapStar m,
    trueShapeLengthSum A AC.complete_domain β (actualCapStarData g a) d
      (fun x => retainedOuterAttachmentWeight τ a.1.val (x 0)) X) ∂wpProbability G g m) = _ at hCensus
  rw [hCensus] at hIntegral
  exact hIntegral.trans ((mul_le_mul' le_rfl (hMean d τ hd₁ hτ)).trans_eq (by
    rw [←ENNReal.ofReal_mul (mul_nonneg hC.le hd)]
    congr 1
    ring))

end WP.V5.Stage1.PruningAttachment
