import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShortWaistPieceRatio
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShrinkingComparisonWindow
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1Gap
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Source

/-! One original short cut realizes all the high-probability geometric
and Neumann conclusions of L.2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.EndpointCuts WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.RandomGeometry.PlanarCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal BigOperators _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)

/-- The entire original short cut has the depth, branch area, isolation
and Neumann gap required by L.2 on a single WP event. All four facts
hold for exactly the same pieces and low-score edges of the actual cut.
The use of the paper's finite-cut M.1 is explicit. -/
theorem original_supercritical_short_geometry_and_gaps
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (M : ℝ) (hM : 0 < M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀, ∃ a : ℝ, 0 < a ∧
      ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
        (_hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
        (R : ℕ → ℝ) (_hR : ∀ᶠ g in atTop, 0 ≤ R g),
        Tendsto (fun g => R g *
          (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) 0).1) atTop (𝓝 0) →
      let q g := primitivePlanarEffectiveScale g (n g)
      let δ g := (supercriticalCutoffs (q g) C_M).1
      let K g := (supercriticalCutoffs (q g) C_M).2.2.1
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, ∀ X ∉ Bad g,
          ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
            (o : T.Orbit g (n g) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components)
            (side : Fin r → Finset (Fin (T.cut o).components)),
            let D := T.cut o
            let Cut := Cuts.cut o X f ho
            (∀ γ, H.length γ ≤ δ g ↔ γ ∈ range f) ∧
            (graph D).IsTree ∧ (Cut.piece root).model.genus = g ∧
            (∀ c, c ≠ root → (Cut.piece c).model.genus = 0) ∧
            (∀ j, D.IsSide j (side j) ∧ D.SideGenus (side j) 0 ∧ root ∉ side j ∧
              H.planarSide (f j) = some (D.cuspSet (side j)) ∧
              ((D.cuspSet (side j)).card : ℝ) ≤ K g) ∧
            (∀ j, ((side j).card : ℝ) ≤ K g) ∧
            (∀ j (p : (graph D).Walk root j), p.IsPath → (p.length : ℝ) ≤ K g) ∧
            (∀ j, (∑ c ∈ side j, (Cut.piece c).model.surface.area univ) ≤
              ENNReal.ofReal (2 * Real.pi * K g)) ∧
            (∀ j, Real.sqrt (q g) * H.length (f j) / (((D.cuspSet (side j)).card : ℝ) - 1) ≤ R g →
              side j = {PlanarCut.childEnd D side j} ∧ PlanarCut.parentEnd D side j = root ∧
                D.internalEdges (side j) = ∅) ∧
            ∀ (hs : WP.Stable g (n g)),
              let B := A.model g (n g) X
              let lc := AC.complete_domain g (n g) X
              let l := sourceLift W g (n g) hs X
              letI : DiscreteTopology l.group := source_lift_discrete B.surface l
              letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F := cutClasses B.surface lc B.curves l (physicalCut A X f)
              ∃ (p : Fin D.components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
                (∀ j, sourceImage B lc l F (p j) = pruningPieceInterior Cut j) ∧
                ∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
                  (pieceDomain l.group F (p j))
                  (pieceDomain_interior_nonempty l.group F (p j) (hp j))
                  (supercriticalPieceGap (q g) a) := by
  obtain ⟨C₀, hC₀, hRatio⟩ := actual_short_waist_cut_tree_and_piece_ratios_high_probability
    A T AC Cuts C MI RG M hM
  refine ⟨C₀, hC₀, ?_⟩
  intro C_M hCM
  let D := 2 * Real.pi * C_M + 1
  have hD : 2 * Real.pi * C_M < D := by simp [D]
  have hD₀ : 0 < D := (mul_pos (by positivity) (hC₀.trans_le hCM)).trans hD
  let a := 1 / (144 * D ^ 2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, ?_⟩
  intro n hn hDensity R hR hRδ
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  obtain ⟨E, hE, hELim, hGood⟩ := hRatio n hn hDensity C_M hCM D hD
  let u g := δ g / (D * Real.log (q g + 2))
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hd : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ, supercriticalCutoffs]; rw [neg_div])
  have hd₀ : ∀ᶠ g in atTop, 0 ≤ δ g := (hQ.eventually_gt_atTop 0).mono
    (fun _ h => Real.rpow_nonneg h.le _)
  obtain ⟨F, hF, hFLim, hIsolation⟩ :=
    WP.V5.Stage1.RootLeafIsolation.original_short_cut_isolation_measurable_envelope
      T C MI M hM n hn hDensity R δ hR hd₀ hd hRδ
  have hFR : Tendsto (fun g => (wpProbability G g (n g)).real (F g)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hFLim
  refine ⟨fun g => E g ∪ F g, fun g => (hE g).union (hF g), ?_, ?_⟩
  · have h := hELim.add hFR
    rw [add_zero] at h
    exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg))
      (Eventually.of_forall (fun g => by
        let _ := wpProbability_isFinite G g (n g)
        exact measureReal_union_le _ _)) h
  have hcollar : 0 < 2 * Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  filter_upwards [hGood, hIsolation, hQ.eventually_gt_atTop 0,
    hd.eventually (eventually_lt_nhds hcollar), eventually_ge_atTop (1 : ℕ)]
    with g hG hIso hq hδ hg
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hFull, hTree, hRoot, hOther, hSides, hDepth,
    hBranch, _, hNative⟩ := hG.2 X (fun h => hX (Or.inl h))
  have hRootPos : 0 < (T.cut o).genus root := by
    rw [← (Cuts.cut o X f ho).genus_eq, hRoot]
    omega
  have hSideCard (j : Fin r) : ((side j).card : ℝ) ≤
      (supercriticalCutoffs (q g) C_M).2.2.1 := by
    have h := WP.V5.Stage1.LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o)
      j (side j) (hSides j).1 (hSides j).2.1
    have hcard : ((side j).card : ℝ) ≤ (((T.cut o).cuspSet (side j)).card : ℝ) := by
      exact_mod_cast (Nat.le_of_succ_le h)
    exact hcard.trans (hSides j).2.2.2.2
  refine ⟨r, f, o, ho, root, side, hFull, hTree, hRoot, hOther, hSides,
    hSideCard, hDepth, hBranch, ?_, ?_⟩
  · exact hIso X (fun h => hX (Or.inr h)) r o f ho root hRootPos side
      (fun j => (hSides j).1) (fun j => (hSides j).2.1)
      (fun j => (hFull _).mpr (mem_range_self j))
  · intro hs
    let l := sourceLift W g (n g) hs X
    obtain ⟨p, hp, hImage, hRatios⟩ := hNative l
    refine ⟨p, hp, hImage, ?_⟩
    intro j
    have hδ₀ : 0 < δ g := Real.rpow_pos_of_pos hq _
    have hgap := source_piece_neumann_gap_of_finiteCut_m1 A T AC hm1 o f ho l
      (p j) (hp j) (δ g) (u g) hδ₀ hδ.le hG.1 (hRatios j).1 (hRatios j).2
    have hGapEq : (u g) ^ 2 / 144 = supercriticalPieceGap (q g) a := by
      have hlog : 0 < Real.log (q g + 2) := Real.log_pos (by linarith)
      unfold u δ supercriticalPieceGap supercriticalCutoffs a
      field_simp [hD₀.ne', hlog.ne']
    rw [hGapEq] at hgap
    exact hgap

end WP.V5.Stage1.SupercriticalActualRates
