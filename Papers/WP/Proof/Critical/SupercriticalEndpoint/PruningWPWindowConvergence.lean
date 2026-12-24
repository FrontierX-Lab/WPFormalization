import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentJointEnergyNative
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWPComparison
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSharpWindowErrors

/-! The WP window errors in the deterministic counting comparison (Q.14). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.PruningWPComparison

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.LeafNeighborhood
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.Spectral.RelativeGeodesic
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningRetainedArea
open WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.PruningRetainedStarComparison WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.PruningAttachment WP.V5.Spectral.SupercriticalStar
open WP.V5.Task2.CriticalMoving

set_option maxHeartbeats 3500000 in
-- All varying cut and spectral quantities are on the same original WP sample.
/-- On a common measurable event of probability tending to one, the
original Q.14 comparison holds on the whole window and both coefficients
approach one under the 17/2 condition. The paper-internal M.1 premise enters through Q.5. -/
theorem pruning_retained_star_window_convergence_from_m1_of_sharp_error_scale
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) {ζ : ℝ} (hζ : 0 < ζ) :
    let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
    let K (g : ℕ) := qWaistCutoff g (n g) C₁
    let δ (g : ℕ) := qPruningLength (n g)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
    let γ (g : ℕ) := (c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon g (n g) ^ 2 / L g ^ 4)
    ∃ B : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (B g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (B g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, γ g ∈ Ioc 0 1 ∧ ∀ X ∉ B g,
        ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
          (o : T.Orbit g (n g) r) (ho : T.orbitMem o X f)
          (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
          let R := Cuts.cut o X f ho
          (∀ ξ, ξ ∈ pruningWaists X (δ g) ↔ ξ ∈ range f) ∧
          (WP.RandomGeometry.PlanarCut.graph (T.cut o)).IsTree ∧
          (R.piece root).model.genus = g ∧
          (∀ v (p : (WP.RandomGeometry.PlanarCut.graph (T.cut o)).Walk root v),
            p.IsPath → (p.length : ℝ) ≤ C₀ * L g) ∧
          (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧ root ∉ side e ∧
            H.planarSide (f e) = some ((T.cut o).cuspSet (side e))) ∧
          (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
            ENNReal.ofReal (2 * Real.pi * K g)) ∧
          ∀ l : SL2Lift (sourceDeck (A.model g (n g) X).surface),
            let M := A.model g (n g) X
            let hcomplete := AC.complete_domain g (n g) X
            letI : DiscreteTopology l.group := source_lift_discrete M.surface l
            letI : IsCancelSMul l.group ℍ := source_lift_free M.surface l
            let F := cutClasses M.surface hcomplete M.curves l (physicalCut A X f)
            let U := actualTrimmedAmbient l.group F (b g)
            ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
              (∀ j, sourceImage M hcomplete l F (p j) =
                (R.piece j).point '' intrinsicInterior (R.piece j).model) ∧
              (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
                (pieceDomain l.group F (p j))
                (pieceDomain_interior_nonempty l.group F (p j) (hp j)) (γ g)) ∧
              let E := retainedSourceEdges A T AC o X f l p side U (b g) (τ g)
              let m₀ := nativeRetainedRootMass A T AC o X f l p side (b g) (τ g)
              let m := nativeRetainedLeafMass A T AC o X f l p side (b g) (τ g)
              let κ := nativeRetainedConductance A T AC o X f l p side (b g) (τ g)
              let Lobs := originalAttachmentGramNorm (T.cut o) side E
                (componentIndex (T.cut o) side E)
                (fun v => (nativeMaskedMeasure A T AC o X f l p (b g) v).real univ)
                (fun e => conductance (H.length (f e))
                  (physicalTrimmingRadius (H.length (f e)) (b g)))
              (∀ e ∈ E, ∀ f ∈ E, ¬ side e ⊂ side f) ∧
              (∑ e ∈ E, nativeSideMass A T AC o X f l p (side e) univ) ≤
                (OrbitSurface.area l.group U).toReal / 2 ∧
              (OrbitSurface.area l.group U).toReal / 2 ≤ m₀ ∧
              Real.pi * (n g : ℝ) / 2 ≤ m₀ ∧
              0 < m₀ ∧
              |pruningComparisonEnergy (δ g) (b g) (γ g) (τ g) (K g) Lobs - 1| < ζ ∧
              (∀ Λ ∈ Icc 0 (W / denseS P g (n g)),
                let aΛ := pruningComparisonMass Λ (b g) (γ g) (C₀ * L g) (τ g) (K g)
                let BΛ := pruningComparisonEnergy (δ g) (b g) (γ g) (τ g) (K g) Lobs
                |aΛ - 1| < ζ ∧ |BΛ / aΛ - 1| < ζ) ∧
              ∀ (hG : PartialSpectral.GraphSingleValued
                  (ActualOperator.closedDifferentialGraph l.group)),
                ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)) →
                ∀ Λ ∈ Icc 0 (W / denseS P g (n g)),
                  let aΛ := pruningComparisonMass Λ (b g) (γ g) (C₀ * L g) (τ g) (K g)
                  let BΛ := pruningComparisonEnergy (δ g) (b g) (γ g) (τ g) (K g) Lobs
                  (starPositiveCount m₀ m κ Λ : ℝ≥0∞) ≤
                    ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
                  ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
                    (starPositiveCount m₀ m κ (BΛ * Λ / aΛ) : ℝ≥0∞) := by
  classical
  dsimp only
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  let K (g : ℕ) := qWaistCutoff g (n g) C₁
  let δ (g : ℕ) := qPruningLength (n g)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
  let a := c ^ 2 / (144 * C₁ ^ 2)
  let γ (g : ℕ) := a * (denseEpsilon g (n g) ^ 2 / L g ^ 4)
  let amp (g : ℕ) := 400 * (1 + δ g / (b g * γ g))
  let err := min ζ 1 / 4
  have hC₁₀ : 0 < C₁ := lt_of_lt_of_le (by norm_num) hC₁
  have ha : 0 < a := by dsimp [a]; positivity
  have herr : 0 < err := div_pos (lt_min hζ zero_lt_one) (by norm_num)
  have herr₁ : err ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have herrζ : err ≤ ζ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hsmallerr : err < ζ := by linarith
  have hEighth := q14_log_eighth_div_scale_tendsto_zero_of_sharp_error_scale P n hn hw
  obtain ⟨hη, hgrowth⟩ := q14_auxiliary_limits_of_sharp_error_scale P n hn hw
  have hbudget := retained_budget_bad_event_tendsto_zero_of_limits T MI n hn hη hgrowth
  obtain ⟨θ, hθ, hEnergy⟩ :=
    window_energy_tolerance_of_log_eighth P n hn hEighth a C₁ ha hC₁₀.le herr
  have hMass := window_mass_uniform_of_log_eighth P n hn hEighth a C₀ C₁ W ha hC₀.le hC₁₀.le hW herr
  let bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | ENNReal.ofReal θ ≤ ENNReal.ofReal (amp g) *
      completePruningAttachmentGram T (δ g) (b g) (τ g) X}
  have hBadMeas (g : ℕ) : MeasurableSet (bad g) :=
    measurableSet_le measurable_const (measurable_const.mul
      (measurable_completePruningAttachmentGram T MI (δ g) (b g) (τ g)))
  have hBad :=
    pruning_amplified_window_tendsto_zero_of_sharp_error_scale T A AC Cuts C MI n hn
      hw a θ ha hθ
  obtain ⟨B, hB, hBlim, hBase⟩ :=
    pruning_retained_star_comparison_high_probability_from_m1_of_retained_budget_limit
      A T AC Cuts C MI RG hm1 n hn hEighth hbudget C₀ C₁ c hC₀ hC₁ hc hcδ W hW
  refine ⟨fun g => B g ∪ bad g, fun g => (hB g).union (hBadMeas g), ?_, ?_⟩
  · have hlim := hBlim.add hBad
    rw [add_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => zero_le
    · exact Eventually.of_forall fun _ => measure_union_le _ _
  filter_upwards [hBase, hMass, hEnergy, eventually_pruning_trim_bounds n hn,
    eventually_ge_atTop 1] with g hLayout hwin hEnergyg htrim hg
  refine ⟨hLayout.1, ?_⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hrootgenus, hdepth, hside, harea, hNative⟩ :=
    hLayout.2 X (fun h => hX (Or.inl h))
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hrootgenus, hdepth, hside, harea, ?_⟩
  intro l
  let M := A.model g (n g) X
  let _ : DiscreteTopology l.group := source_lift_discrete M.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free M.surface l
  obtain ⟨p, hp, hY, hgap, hnest, hmass, hhalf, hrootCusp, hpos, hcomparison⟩ := hNative l
  obtain ⟨_, hsmall, _, hδ, _⟩ := htrim
  let F := cutClasses M.surface (AC.complete_domain g (n g) X) M.curves l (physicalCut A X f)
  let E := retainedSourceEdges A T AC o X f l p side (actualTrimmedAmbient l.group F (b g))
    (b g) (τ g)
  let norm := originalAttachmentGramNorm (T.cut o) side E (componentIndex (T.cut o) side E)
    (fun v => (nativeMaskedMeasure A T AC o X f l p (b g) v).real univ)
    (fun i => conductance (H.length (f i)) (physicalTrimmingRadius (H.length (f i)) (b g)))
  have hLg : 0 < L g := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n g)])
  have hb₀ : 0 < b g := inv_pos.mpr (Real.sqrt_pos.mpr hLg)
  have hImage : Finset.univ.image f = pruningWaists (H := H) X (δ g) := by
    ext q
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using (hfamily q).symm
  have hRank : (pruningWaists (H := H) X (δ g)).card = r := by
    rw [←hImage,Finset.card_image_of_injective _ (T.orbit_injective o X f ho),
      Finset.card_univ,Fintype.card_fin]
  have hPlan (i : Fin r) : ∃ S, (T.cut o).PlanarSide i S :=
    ⟨_,side i,(hside i).1,(hside i).2.1,rfl⟩
  have hlen (i : Fin r) : H.length (f i) ≤ δ g :=
    (mem_pruningWaists.mp ((hfamily (f i)).mpr (Set.mem_range_self i))).1
  have hCanonical : orbitPlanarSides (T.cut o) = side :=
    orbitPlanarSides_eq_of_planar T hg o side (fun i => (hside i).1) (fun i => (hside i).2.1)
  have hJoint := complete_pruning_attachment_gram_has_exact_joint_energy_representers T A AC Cuts
    o X f ho l hg (b g) (δ g) (τ g) hb₀ hsmall hδ hRank hPlan hlen p hp hY
  dsimp only at hJoint
  rw [hCanonical] at hJoint
  obtain ⟨z, _, hPhysical, hMeasured⟩ := hJoint ⟨hnest,hhalf⟩
  have hNorm : ENNReal.ofReal norm = completePruningAttachmentGram T (δ g) (b g) (τ g) X := by
    rw [show norm = representedAttachmentGramNorm (T.cut o) side E _ z from hPhysical,hMeasured]
  have hamp : 0 ≤ amp g := by
    have hγg : 0 < γ g := hLayout.1.1
    have hδg : 0 ≤ δ g := inv_nonneg.mpr hLg.le
    exact mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (div_nonneg hδg (mul_pos hb₀ hγg).le))
  have htheta : amp g * norm ≤ θ := by
    have hbad : X ∉ bad g := fun h => hX (Or.inr h)
    have hlt : ENNReal.ofReal (amp g * norm) < ENNReal.ofReal θ := by
      rw [ENNReal.ofReal_mul hamp,hNorm]
      exact lt_of_not_ge hbad
    exact (ENNReal.ofReal_lt_ofReal_iff hθ).mp hlt |>.le
  have hEnergyErr : |pruningComparisonEnergy (δ g) (b g) (γ g) (τ g) (K g) norm - 1| < err :=
    hEnergyg norm htheta
  refine ⟨p, hp, hY, hgap, hnest, hmass, hhalf, hrootCusp, hpos, hEnergyErr.trans hsmallerr, ?_,
    hcomparison⟩
  intro Λ hΛ
  have hMassErr := hwin Λ hΛ
  let mass := pruningComparisonMass Λ (b g) (γ g) (C₀ * L g) (τ g) (K g)
  let energy := pruningComparisonEnergy (δ g) (b g) (γ g) (τ g) (K g) norm
  have hmass₀ : 0 < mass := by
    change |mass - 1| < err at hMassErr
    linarith only [(abs_lt.mp hMassErr).1, herr₁]
  have hRatio : |energy / mass - 1| < ζ := by
    have hrew : energy / mass - 1 = ((energy - 1) - (mass - 1)) / mass := by
      field_simp [hmass₀.ne']
      <;> ring
    rw [hrew, abs_div, abs_of_pos hmass₀, div_lt_iff₀ hmass₀]
    have htri : |(energy - 1) - (mass - 1)| ≤ |energy - 1| + |mass - 1| := abs_sub _ _
    have hlower : 3 / 4 ≤ mass := by
      change |mass - 1| < err at hMassErr
      linarith only [(abs_lt.mp hMassErr).1, herr₁]
    have hpos' := mul_le_mul_of_nonneg_left hlower hζ.le
    linarith only [hpos', htri, hMassErr, hEnergyErr, herrζ, hζ]
  exact ⟨hMassErr.trans hsmallerr, hRatio⟩

set_option maxHeartbeats 3500000 in
-- All varying cut and spectral quantities are on the same original WP sample.
/-- On a common measurable event of probability tending to one, the
original Q.14 comparison holds on the whole window and both coefficients
approach one. The paper-internal M.1 premise enters through Q.5. -/
theorem pruning_retained_star_window_convergence_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) {ζ : ℝ} (hζ : 0 < ζ) : type_of% (
      pruning_retained_star_window_convergence_from_m1_of_sharp_error_scale A T AC Cuts C MI RG hm1 n hn
        (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw) C₀ C₁ c hC₀ hC₁ hc hcδ W hW hζ
  ) :=
  pruning_retained_star_window_convergence_from_m1_of_sharp_error_scale A T AC Cuts C MI RG hm1 n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw) C₀ C₁ c hC₀ hC₁ hc hcδ W hW hζ

end WP.V5.Stage1.PruningWPComparison
