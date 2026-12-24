import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1CutoffMean
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCutoffTrial
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPPhysicalRelabel

/-! The original intrinsic failure probability at a fixed cusp of (N.6). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Set MeasureTheory Filter
open scoped Classical ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ModifiedArea
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

universe u v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

private theorem original_wp_fixed_cutoff_failure_meas_and_exchange
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hs : WP.Stable 0 (N+2))
    (D : ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet : ∀ (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (M : NNReal) (a E : ℝ≥0∞) :
    let μ := wpProbability G 0 (N+2)
    let bad : G.Moduli 0 (N+2) (fun _ => 0) → Fin (N+2) → Prop := fun X j =>
      let C := (W.typeData 0 (N+2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E
    (∀ j, NullMeasurableSet {X | bad X j} μ) ∧
      ∀ i j, μ {X | bad X i} = μ {X | bad X j} := by
  intro μ bad
  let code := fun X => (D.encode X).1
  let S := (oldTreeRootCutoffSuccess M a E)ᶜ
  have hMap : μ.map code = fixedSizeTreeMeasure 0 N := D.normalized_tree_law
  have hCode : Measurable code := measurable_fst.comp D.measurable_encode
  have hS : NullMeasurableSet S (μ.map code) :=
    hMap.symm ▸ (hChoquet _ (analyticSet_old_tree_root_cutoff_success M a E)).compl
  have hRoot : NullMeasurableSet {X | bad X 0} μ := by
    apply (hS.preimage (hCode.quasiMeasurePreserving μ)).congr
    filter_upwards [old_wp_root_cutoff_success_readout_ae D M a E] with X hX
    exact propext hX.not.symm
  have hTrans (i j : Fin (N+2)) : ∃ e : G.Moduli 0 (N+2) (fun _ => 0) ≃ᵐ
      G.Moduli 0 (N+2) (fun _ => 0), MeasurePreserving e μ μ ∧
        {X | bad X i} = e ⁻¹' {X | bad X j} := by
    obtain ⟨e,hMP,hEq⟩ := original_wp_cusp_cutoff_relabel_iff W hRelabel (N+2) hs
      (Equiv.swap i j) M a E
    refine ⟨e,hMP,?_⟩
    ext X
    exact (by
      simpa only [Equiv.swap_apply_left] using (hEq X i).not :
      bad X i ↔ bad (e X) j)
  have hm (i : Fin (N+2)) : NullMeasurableSet {X | bad X i} μ := by
    obtain ⟨e,hMP,he⟩ := hTrans i 0
    rw [he]
    exact hRoot.preimage hMP.quasiMeasurePreserving
  refine ⟨hm,?_⟩
  intro i j
  obtain ⟨e,hMP,he⟩ := hTrans i j
  rw [he]
  exact hMP.measure_preimage (hm j)

include T MI Slices in
/-- The actual fixed-label conclusion of (N.6), using exactly the
intrinsic cutoff and its parameters in the WP mean bound. The event
is null-measurable and has a Borel hull of the same probability. -/
theorem wp_original_n6_fixed_label_failure_rate
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ), 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (u : ℝ), u₀ ≤ u →
    let μ := wpProbability G 0 (N+2)
    let bad := {X : G.Moduli 0 (N+2) (fun _ => 0) |
      let C := (W.typeData 0 (N+2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))}
    NullMeasurableSet bad μ ∧
    ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧ bad ⊆ B ∧
      μ bad = μ B ∧ μ B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) := by
  obtain ⟨M,u₀,E,Q,C₀,hu₀,hE,hQ,hC,hRate⟩ := wp_original_n1_bad_label_mean W T MI Slices
    hMin hHess hBow hArea hHeat hBishop hCap hResistance
  refine ⟨M,u₀,E,Q,C₀,hu₀,hE,hQ,hC,?_⟩
  intro N hN hs j u hu μ bad
  obtain ⟨hMeas,hExch⟩ := original_wp_fixed_cutoff_failure_meas_and_exchange W F N hs (D N hs)
    (hChoquet N) hRelabel M (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))
  let intrinsic (X : G.Moduli 0 (N+2) (fun _ => 0)) (j : Fin (N+2)) : Prop :=
    let C := (W.typeData 0 (N+2) hs).sourceCusps X
    let _ := C.discrete
    let _ := C.free
    ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
      (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))
  obtain ⟨B,hB,hSub,hMass⟩ :=
    bad_fixed_label_borel_hull_eq_mean μ j intrinsic hMeas (fun k => hExch k j)
  let B' := toMeasurable μ bad
  refine ⟨hMeas j,B',measurableSet_toMeasurable _ _,subset_toMeasurable _ _,
    (measure_toMeasurable _).symm,?_⟩
  rw [measure_toMeasurable]
  exact (measure_mono hSub).trans (hMass.le.trans (hRate (N+2) (by omega) hs u hu))

end WP.V5.CuspOpening
