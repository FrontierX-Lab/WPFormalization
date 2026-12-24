import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ActualWindowComparison
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Probability
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScoreComparison
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! The precise remaining bounded-density same-surface cut and gap input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.EndpointCuts
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

/-- Same-surface bounded-density cut and Neumann gap hypotheses. All
objects are actual, including the full short-waist catalogue and every
piece in the common lift. -/
def SupercriticalCutGapEvent {SB : SourceBundle A AC.complete_domain}
    (W₀ : ClassicalWPSource SB) (n : ℕ → ℕ) (a C_M : ℝ) : Prop :=
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let K g := (supercriticalCutoffs (q g) C_M).2.2.1
  ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
    (∀ g, MeasurableSet (Bad g)) ∧
    Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
    ∀ᶠ g in atTop, ∀ X ∉ Bad g,
      ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
        (o : T.Orbit g (n g) r) (hf : T.orbitMem o X f)
        (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
        (∀ c, c ∈ pruningWaists (H := H) X (δ g) ↔ c ∈ range f) ∧
        0 < (T.cut o).genus root ∧
        (∀ j, (T.cut o).IsSide j (side j) ∧ (T.cut o).SideGenus (side j) 0 ∧
          H.planarSide (f j) = some ((T.cut o).cuspSet (side j)) ∧
          (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K g) ∧
        ∀ (hs : Stable g (n g)),
          let l := sourceLift W₀ g (n g) hs X
          let B := A.model g (n g) X
          let hc := AC.complete_domain g (n g) X
          letI : DiscreteTopology l.group := source_lift_discrete B.surface l
          letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
          let F := cutClasses B.surface hc B.curves l (physicalCut A X f)
          let pieces := (Cuts.cut o X f hf).piece
          ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
            (∀ j, sourceImage B hc l F (p j) = (pieces j).point '' intrinsicInterior (pieces j).model) ∧
            (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
              (pieceDomain l.group F (p j))
              (pieceDomain_interior_nonempty l.group F (p j) (hp j))
              (supercriticalPieceGap (q g) a))

/-- The exact isolation event used by the actual comparisons is the one
at P*R, with its own measurable probability bound. -/
theorem actual_supercritical_isolation_event (MI : MirzakhaniIntegration G H T)
    (M : ℝ) (hM : 0 < M) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) (C_M : ℝ) :
    let q g := primitivePlanarEffectiveScale g (n g)
    let δ g := (supercriticalCutoffs (q g) C_M).1
    let R g := (supercriticalCutoffs (q g) C_M).2.2.2.1
    let Bad (g : ℕ) : Set (G.Moduli g (n g) fun _ => 0) := nestedPathEvent T (physicalP*R g) (δ g)
    (∀ g, MeasurableSet (Bad g)) ∧ Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) := by
  dsimp only
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let R g := (supercriticalCutoffs (q g) C_M).2.2.2.1
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hP : 0 ≤ physicalP := by unfold physicalP; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by
      change (q g)^(-(1/10:ℝ))=(q g)^(-1/10:ℝ)
      rw [neg_div])
  have hprod : Tendsto (fun g => (physicalP*R g)*δ g) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).comp hQ).const_mul physicalP
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hQ.eventually_gt_atTop (0:ℝ)] with g hg
    change physicalP*(q g)^(-(1/20:ℝ)) = (physicalP*(q g)^(1/20:ℝ))*(q g)^(-1/10:ℝ)
    rw [mul_assoc,←Real.rpow_add hg]
    congr 2
    norm_num
  obtain ⟨hm,hh⟩ := original_nested_path_probability_tendsto_zero T MI M hM n hn hDensity
    (fun g => physicalP*R g) δ ((hQ.eventually_gt_atTop 0).mono
      (fun g hg => mul_nonneg hP (Real.rpow_nonneg hg.le _)))
    ((hQ.eventually_gt_atTop 0).mono (fun g hg => Real.rpow_nonneg hg.le _)) hδ hprod
  exact ⟨hm, by simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hh)⟩

end WP.V5.Stage1.SupercriticalActualRates
