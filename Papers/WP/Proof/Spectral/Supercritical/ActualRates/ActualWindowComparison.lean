import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShrinkingComparisonWindow
import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Count
import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.SourceLower

/-! The paired full-multiplicity (17.6) comparison on a single realized
bounded-density cut with the original piece gaps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualLowSpaceJ WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.FermiCollar WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Spectral.SupercriticalStar
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

private lemma star_count_mono {r : ℕ} (m₀ : ℝ) (m κ : Fin r → ℝ) {s t : ℝ}
    (hst : s ≤ t) : starPositiveCount m₀ m κ s ≤ starPositiveCount m₀ m κ t := by
  unfold starPositiveCount
  apply Finset.card_le_card
  intro j hj
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨h1,h2,h3.trans hst⟩

private lemma star_count_at_zero {r : ℕ} (m₀ : ℝ) (m κ : Fin r → ℝ) :
    starPositiveCount m₀ m κ 0 = 0 := by
  unfold starPositiveCount
  have h (a : ℝ) : ¬(0<a ∧ a≤0) := fun b => (not_lt_of_ge b.2) b.1
  simp [h]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (C : CollarGeometry G H T)

include C in
/-- The original two-sided count inequality (17.6) holds on every
realized cut with the prescribed piece gaps and the original isolation
condition. One multiplier serves every threshold of the full window.
Both comparisons are on the same physical star and actual Laplacian. -/
theorem actual_supercritical_window_count_sandwich (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (a C_M t : ℝ) (ha : 0 < a) (hC : 0 < C_M) (ht : 0 ≤ t) :
    let q (g : ℕ) := primitivePlanarEffectiveScale g (n g)
    let distortion g := supercriticalWindowDistortion (q g) a C_M t
    Tendsto distortion atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ {k : ℕ} (X : G.Moduli g (n g) (fun _ => 0))
        (o : T.Orbit g (n g) k) (f : Fin k → H.Primitive g (n g) X)
        (hf : T.orbitMem o X f) (l : SL2Lift (sourceDeck (A.model g (n g) X).surface)),
        let B := A.model g (n g) X
        let hc := AC.complete_domain g (n g) X
        letI : DiscreteTopology l.group := source_lift_discrete B.surface l
        letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
        let F := cutClasses B.surface hc B.curves l (physicalCut A X f)
        let pieces := (Cuts.cut o X f hf).piece
        let (δ,b,K,R,τ) := supercriticalCutoffs (q g) C_M
        let γ := supercriticalPieceGap (q g) a
        ∀ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
          (∀ j, sourceImage B hc l F (p j) = (pieces j).point '' intrinsicInterior (pieces j).model) →
          ∀ (side : Fin k → Finset (Fin (T.cut o).components))
            (root : Fin (T.cut o).components),
          (0 < (T.cut o).genus root) →
          (∀ j, (T.cut o).IsSide j (side j)) →
          (∀ j, (T.cut o).SideGenus (side j) 0) →
          (∀ j, (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K) →
          (∀ j, H.length (f j) ≤ δ) →
          X ∉ nestedPathEvent T (physicalP*R) δ →
          (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
            (pieceDomain l.group F (p j))
            (pieceDomain_interior_nonempty l.group F (p j) (hp j)) γ) →
          ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)),
            ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)) →
            ∀ Λ ∈ Icc 0 (t/Real.sqrt (q g)),
              let m₀ := nativeRetainedRootMass A T AC o X f l p side b τ
              let m := nativeRetainedLeafMass A T AC o X f l p side b τ
              let κ := nativeRetainedConductance A T AC o X f l p side b τ
              (starPositiveCount m₀ m κ Λ : ℝ≥0∞) ≤
                ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
              ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
                (starPositiveCount m₀ m κ (distortion g * Λ) : ℝ≥0∞) := by
  dsimp only
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  refine ⟨(supercritical_window_distortion_tendsto_one a C_M t ha).comp hQ,?_⟩
  have hwin := hQ.eventually (supercritical_comparison_window a C_M t ha hC ht)
  filter_upwards [hwin,eventually_ge_atTop (17:ℕ)] with g hWin hg
  intro k X o f hf l
  let q := primitivePlanarEffectiveScale g (n g)
  let δ := (supercriticalCutoffs q C_M).1
  let b := (supercriticalCutoffs q C_M).2.1
  let K := (supercriticalCutoffs q C_M).2.2.1
  let R := (supercriticalCutoffs q C_M).2.2.2.1
  let τ := (supercriticalCutoffs q C_M).2.2.2.2
  let γ := supercriticalPieceGap q a
  let _ : DiscreteTopology l.group := source_lift_discrete (A.model g (n g) X).surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free (A.model g (n g) X).surface l
  intro p hp hY side root hroot hside hgen hcap hlen hX hgap hG hnc Λ hΛ
  obtain ⟨hq,hb,hsmall,hδ,hcollar,hR,hK,hγ,hDist,hFor⟩ := hWin
  obtain ⟨h4,h52,hRoot,hRatio⟩ := hFor Λ hΛ
  let m₀ := nativeRetainedRootMass A T AC o X f l p side b τ
  let m := nativeRetainedLeafMass A T AC o X f l p side b τ
  let κ := nativeRetainedConductance A T AC o X f l p side b τ
  let c := supercriticalWindowDistortion q a C_M t
  change (starPositiveCount m₀ m κ Λ : ℝ≥0∞) ≤
    ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
    ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤ (starPositiveCount m₀ m κ (c*Λ):ℝ≥0∞)
  constructor
  · by_cases hpos : 0 < Λ
    · exact source_retained_star_count_le_actual A T AC Cuts o X f hf l C hg p hp hY side hside hgen
        root hroot b R δ hb hsmall hδ hcollar hq hlen hX hG hnc Λ hpos h4
    · have hzero : Λ = 0 := le_antisymm (le_of_not_gt hpos) hΛ.1
      rw [hzero,star_count_at_zero,Nat.cast_zero]
      exact zero_le
  · have hU := source_actual_low_count_le_retained_star A T AC Cuts o X f hf l C hg p hp hY
      side hside hgen root hroot K hK hcap b R δ hb hsmall hδ hcollar hR hq hlen hX hG
      γ hγ.1 hγ.2 hgap Λ hΛ.1 h52 hRoot
    change ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
      (starPositiveCount m₀ m κ
        (supercriticalEnergyCoefficient q a C_M * Λ / (supercriticalMassRoot q a C_M Λ)^2):ℝ≥0∞) at hU
    refine hU.trans ?_
    apply Nat.cast_le.mpr
    apply star_count_mono
    rw [←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hRatio hΛ.1

end WP.V5.Stage1.SupercriticalActualRates
