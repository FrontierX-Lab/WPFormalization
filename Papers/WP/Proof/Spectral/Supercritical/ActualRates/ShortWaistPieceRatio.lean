import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShortWaistBranches
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.LongLowRatioWaists
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCanonicalPieces

/-! The internal common-boundary ratios of the original cut pieces in
Lemma L.2, before the application of Lemma M.1. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.V5.CommonBoundary
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster WP.RandomGeometry.PlanarCut
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
/-- An intrinsic primitive in the interior of an actual cut component
cannot be short when the cut is the full ambient short catalogue. -/
theorem actual_full_short_cut_excludes_short_interiors
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    {f : Fin r → H.Primitive g n X} {o : T.Orbit g n r}
    (ho : T.orbitMem o X f) {δ : ℝ}
    (hFull : ∀ γ, H.length γ ≤ δ → γ ∈ range f) (j : Fin (T.cut o).components) :
    let Q := (Cuts.cut o X f ho).piece j
    ∀ β : Q.model.curves.Primitive,
      Q.model.curves.trace β ⊆ intrinsicInterior Q.model → δ < Q.model.curves.length β := by
  dsimp only
  let Q := (Cuts.cut o X f ho).piece j
  intro β hInterior
  by_contra! hShort
  let γ := (A.primitiveEquiv g n X).symm (Q.primitiveProjection β)
  have hγ : A.primitiveEquiv g n X γ = Q.primitiveProjection β := Equiv.apply_symm_apply _ _
  have hγShort : H.length γ ≤ δ := by
    rw [← A.length_eq, hγ, Q.length_preserved]
    exact hShort
  obtain ⟨e, he⟩ := hFull γ hγShort
  have hγInterior : (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) ⊆
      pruningPieceInterior (Cuts.cut o X f ho) j := by
    rw [hγ, intrinsicPiece_trace_projection Q β]
    exact image_mono hInterior
  obtain ⟨p, hp⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty (A.model g n X) (A.primitiveEquiv g n X γ)
  have hComplement := hγInterior hp
  rw [pruningPieceInterior, (Cuts.cut o X f ho).image_eq] at hComplement
  exact hComplement.choose e (by simpa only [pruningTrace, he] using hp)

set_option maxHeartbeats 4000000 in
/-- On a measurable event of original WP probability tending to one, the
root and every other piece in the complete short cut have internal
common-boundary infimum at least `δ/(D log(Q+2))`. The closed components
belong to the same original SL lift that supplies the source domains. -/
theorem actual_short_waist_cut_tree_and_piece_ratios_high_probability
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (M : ℝ) (hM : 0 < M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
        (_hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g), ∀ C_M ≥ C₀, ∀ D > 2*Real.pi*C_M,
      let q g := primitivePlanarEffectiveScale g (n g)
      let δ g := (supercriticalCutoffs (q g) C_M).1
      let K g := (supercriticalCutoffs (q g) C_M).2.2.1
      let u g := δ g/(D*Real.log (q g+2))
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, u g ∈ Ioc 0 1 ∧
          ∀ X ∉ Bad g,
            ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
              (o : T.Orbit g (n g) r) (ho : T.orbitMem o X f)
              (root : Fin (T.cut o).components)
              (side : Fin r → Finset (Fin (T.cut o).components)),
              let R := Cuts.cut o X f ho
              (∀ γ, H.length γ ≤ δ g ↔ γ ∈ range f) ∧
              (graph (T.cut o)).IsTree ∧ (R.piece root).model.genus = g ∧
              (∀ c, c ≠ root → (R.piece c).model.genus = 0) ∧
              (∀ j, (T.cut o).IsSide j (side j) ∧ (T.cut o).SideGenus (side j) 0 ∧
                root ∉ side j ∧ H.planarSide (f j) = some ((T.cut o).cuspSet (side j)) ∧
                (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K g) ∧
              (∀ j (p : (graph (T.cut o)).Walk root j), p.IsPath → (p.length : ℝ) ≤ K g) ∧
              (∀ j, (∑ c ∈ side j, (R.piece c).model.surface.area univ) ≤
                ENNReal.ofReal (2 * Real.pi * K g)) ∧
              (∀ c, c ≠ root → (R.piece c).model.surface.area univ ≤
                ENNReal.ofReal (2 * Real.pi * K g)) ∧
              ∀ (l : SL2Lift (sourceDeck (A.model g (n g) X).surface)),
                let B := A.model g (n g) X
                let hc := AC.complete_domain g (n g) X
                letI : DiscreteTopology l.group := source_lift_discrete B.surface l
                letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
                let F₀ := physicalCut A X f
                let F := cutClasses B.surface hc B.curves l F₀
                ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
                  (∀ j, sourceImage B hc l F (p j) = pruningPieceInterior R j) ∧
                  ∀ j,
                    let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F₀
                      (physicalCut_simple A T AC o X f ho)
                      (physicalCut_disjoint A T AC o X f ho) (p j) (hp j)
                    (∀ k, Q.model.curves.length (Q.boundary.curve k) ≤ δ g) ∧
                    ENNReal.ofReal (u g) ≤ internalCommonBoundaryInfimum Q := by
  obtain ⟨C₁, hC₁, hGeo⟩ :=
    actual_short_waist_cut_tree_uniform_probability T MI A AC Cuts C M hM
  obtain ⟨C₂, hC₂, hLong⟩ :=
    actual_long_waist_event_uniform_probability T MI M hM
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro n hn hDensity C_M hC_M D hD
  dsimp only
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let K g := (supercriticalCutoffs (q g) C_M).2.2.1
  let L g := Real.log (q g+2)
  let u g := δ g/(D*L g)
  have hC_M₀ : 0 < C_M := hC₁.trans_le ((le_max_left _ _).trans hC_M)
  have hD₀ : 0 < D := (mul_pos (by positivity) hC_M₀).trans hD
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 hQ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ, supercriticalCutoffs]; rw [neg_div])
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hδ.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (hL.const_mul_atTop hD₀))
    rw [mul_zero] at h
    simpa only [u, div_eq_mul_inv, Function.comp_def] using h
  have hu₀ : ∀ᶠ g in atTop, 0 < u g := by
    filter_upwards [hQ.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with g hq hl
    exact div_pos (Real.rpow_pos_of_pos hq _) (mul_pos hD₀ hl)
  have hng := pants_fast_cusps_tendsto_atTop n hn
  obtain ⟨E, hE, hElim, hEGeo⟩ := hGeo n hn hDensity C_M ((le_max_left _ _).trans hC_M)
  obtain ⟨F, hF, hFlim, hFGeo⟩ := original_physical_common_boundary_measurable_exclusion
    A T AC Cuts MI RG M hM id n tendsto_id hng hDensity u hu₀ hu
  let J g := qLongWaistEvent H g (n g) (K g) (u g)
  have hJlim : Tendsto (fun g => (wpProbability G g (n g)).real (J g)) atTop (𝓝 0) :=
    hLong n hn hDensity C_M ((le_max_right _ _).trans hC_M) D hD₀
  refine ⟨fun g => E g ∪ F g ∪ J g, fun g => ((hE g).union (hF g)).union
    (qLongWaistEvent_measurable H g (n g) (K g) (u g)), ?_, ?_⟩
  · have hFlim' : Tendsto (fun g => (wpProbability G g (n g)).real (F g)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, id_eq] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hFlim
    have h := (hElim.add hFlim').add hJlim
    rw [add_zero, add_zero] at h
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ h
    exact Eventually.of_forall (fun g => by
      let _ := wpProbability_isFinite G g (n g)
      exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  filter_upwards [hEGeo, hFGeo, hu₀, hu.eventually (eventually_lt_nhds zero_lt_one),
    hQ.eventually_gt_atTop 0, hL.eventually_gt_atTop 0, eventually_ge_atTop (1 : ℕ)]
    with g hEg hFg hug hu1 hq hlog hg
  refine ⟨⟨hug, hu1.le⟩, ?_⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hFull, hTree, hRoot, hOther, hSide, hDepth, hBranch, hArea, _⟩ :=
    hEg X (fun hx => hX (Or.inl (Or.inl hx)))
  have hCompeting := hFg X (fun hx => hX (Or.inl (Or.inr hx)))
  have hK : 0 ≤ K g := mul_nonneg hC_M₀.le hlog.le
  have hLpos : 0 < L g := hlog
  have hδpos : 0 < δ g := Real.rpow_pos_of_pos hq _
  have hδK : 2*Real.pi*u g*K g < δ g := by
    have hEq : 2*Real.pi*u g*K g = (2*Real.pi*C_M)*δ g/D := by
      change 2*Real.pi*(δ g/(D*L g))*(C_M*L g) = _
      field_simp [hD₀.ne', hLpos.ne']
    rw [hEq]
    exact (div_lt_iff₀ hD₀).mpr (by
      simpa only [mul_comm (δ g)] using mul_lt_mul_of_pos_right hD hδpos)
  refine ⟨r, f, o, ho, root, side, hFull, hTree, hRoot, hOther, hSide, hDepth, hBranch, hArea, ?_⟩
  intro l
  have heach j := native_pruning_piece_boundary_and_ratio_of_nonroot_length A T AC Cuts ho l hg
    root side (fun e => (hSide e).1) (fun e => (hSide e).2.2.1) hug.le hK hδK
    (fun γ hγ => (hFull γ).mp ((mem_pruningWaists.mp hγ).1))
    (fun e => (hFull _).mpr (mem_range_self e))
    hCompeting (fun hx => hX (Or.inr hx)) hArea
    (fun j _ β _ hi hlen =>
      (actual_full_short_cut_excludes_short_interiors A T AC Cuts ho
        (fun γ => (hFull γ).mp) j β hi).not_ge hlen) j
  choose p hp himage hshort hratio using heach
  exact ⟨p, hp, himage, fun j => ⟨hshort j, hratio j⟩⟩

set_option maxHeartbeats 4000000 in
/-- On a measurable event of original WP probability tending to one, the
root and every other piece in the complete short cut have internal
common-boundary infimum at least `δ/(D log(Q+2))`. The closed components
belong to the same original SL lift that supplies the source domains. -/
theorem actual_short_waist_cut_tree_piece_ratios_high_probability
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀, ∀ D > 2*Real.pi*C_M,
      let q g := primitivePlanarEffectiveScale g (n g)
      let δ g := (supercriticalCutoffs (q g) C_M).1
      let K g := (supercriticalCutoffs (q g) C_M).2.2.1
      let u g := δ g/(D*Real.log (q g+2))
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, u g ∈ Ioc 0 1 ∧
          ∀ X ∉ Bad g,
            ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
              (o : T.Orbit g (n g) r) (ho : T.orbitMem o X f)
              (root : Fin (T.cut o).components)
              (side : Fin r → Finset (Fin (T.cut o).components)),
              let R := Cuts.cut o X f ho
              (∀ γ, H.length γ ≤ δ g ↔ γ ∈ range f) ∧
              (graph (T.cut o)).IsTree ∧ (R.piece root).model.genus = g ∧
              (∀ j, (T.cut o).IsSide j (side j) ∧ (T.cut o).SideGenus (side j) 0 ∧
                root ∉ side j ∧ H.planarSide (f j) = some ((T.cut o).cuspSet (side j)) ∧
                (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K g) ∧
              ∀ (l : SL2Lift (sourceDeck (A.model g (n g) X).surface)),
                let B := A.model g (n g) X
                let hc := AC.complete_domain g (n g) X
                letI : DiscreteTopology l.group := source_lift_discrete B.surface l
                letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
                let F₀ := physicalCut A X f
                let F := cutClasses B.surface hc B.curves l F₀
                ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
                  (∀ j, sourceImage B hc l F (p j) = pruningPieceInterior R j) ∧
                  ∀ j,
                    let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F₀
                      (physicalCut_simple A T AC o X f ho)
                      (physicalCut_disjoint A T AC o X f ho) (p j) (hp j)
                    (∀ k, Q.model.curves.length (Q.boundary.curve k) ≤ δ g) ∧
                    ENNReal.ofReal (u g) ≤ internalCommonBoundaryInfimum Q := by
  obtain ⟨C₀, hC₀, hResult⟩ := actual_short_waist_cut_tree_and_piece_ratios_high_probability
    A T AC Cuts C MI RG M hM
  refine ⟨C₀, hC₀, ?_⟩
  intro C_M hCM D hD
  obtain ⟨Bad, hBad, hLim, hGood⟩ := hResult n hn hDensity C_M hCM D hD
  refine ⟨Bad, hBad, hLim, hGood.mono fun g hg => ⟨hg.1, ?_⟩⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hFull, hTree, hRoot, _, hSide, _, _, _, hNative⟩ :=
    hg.2 X hX
  exact ⟨r, f, o, ho, root, side, hFull, hTree, hRoot, hSide, hNative⟩

end WP.V5.Stage1.SupercriticalActualRates
