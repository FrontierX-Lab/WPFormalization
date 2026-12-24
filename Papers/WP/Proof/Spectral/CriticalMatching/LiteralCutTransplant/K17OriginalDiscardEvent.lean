import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.K17SameSurfaceSupports
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderCampbell
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPantsMeasurable
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical

/-! The original K.12 discard event and the simultaneous physical cut (K.17). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.CoreSL
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Critical.DisjointPants
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)

/-- Loss of any candidate in the original closed model threshold. -/
def originalK17DiscardSet {g n : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g n) (a c : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  let S := edgeWaistCutoff a c
  {X | (originalMovingGoodBin AC Cuts hg X S (sourceLift W g n hs X) (edgeGoodRadius g c) (Icc 0 S)).card
    < pantsEnergyCount H X (1/4-a*c^2)}

theorem measurableSet_originalK17DiscardSet {g n : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (ht : a*c^2 < 1/4) :
    MeasurableSet (originalK17DiscardSet AC Cuts W hg hs a c) :=
  measurableSet_lt
    (measurable_originalMovingGoodBin_card AC Cuts hs hg B (sourceLift W g n hs) _ _ _ measurableSet_Icc)
    (pantsEnergyCount_measurable H _ (sub_pos.mpr ht) (sub_lt_self _ (mul_pos ha (sq_pos_of_pos hc))))

/-- Outside the singleton (K.12) loss, the full closed model threshold
is carried by one original cut, with its entire (K.17) neighborhoods
embedded simultaneously. The indexing is onto the actual catalogue. -/
theorem original_K17_full_cut_of_no_discard
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    {g n : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (ht : a*c^2 < 1/4)
    (X : G.Moduli g n (fun _ => 0)) (hX : X ∉ originalK17DiscardSet AC Cuts W hg hs a c) :
    let k := pantsEnergyCount H X (1/4-a*c^2)
    let l := sourceLift W g n hs X
    let B₀ := A.model g n X
    ∃ (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X),
      ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
      (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
      Set.range κ = ↑(H.shortPlanar X 2 (edgeWaistCutoff a c)) ∧
      (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-a*c^2) ∧
      let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves l (physicalCut A X κ)
      let R' := edgeGoodRadius g c
      ∃ (z : Fin k → ℍ) (_hz : ∀ i, z i ∈ cutOpen l.group F),
        (∀ i, sourceImage B₀ (AC.complete_domain g n X) l F (z i) =
          ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
        Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => R')) ∧
        let V (i : Fin k) := ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) R'
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧
        ∀ i, ActualNativeMovingFunnelTrial l.group (V i) g c a
          (modelEnergy (H.length (κ i))) (H.length (κ i)) := by
  dsimp only
  let k := pantsEnergyCount H X (1/4-a*c^2)
  let S := edgeWaistCutoff a c
  let R' := edgeGoodRadius g c
  let l := sourceLift W g n hs X
  let Full := H.shortPlanar X 2 S
  let Good := originalMovingGoodBin AC Cuts hg X S l R' (Icc 0 S)
  have hCard : Full.card = k := by
    dsimp only [Full,k,S]
    rw [pantsEnergyCount_eq_prefix H X _ _ (moving_edge_model_energy_iff_cutoff a c ha hc ht),
      HyperbolicCurveGeometry.pantsCount,H.planarCount_eq_card]
  have hSub : Good ⊆ Full := fun γ hγ =>
    ((mem_originalMovingGoodBin AC Cuts hg X S l R' (Icc 0 S) γ).mp hγ).2.1
  have hAll : Good = Full := Finset.eq_of_subset_of_card_le hSub (hCard ▸ le_of_not_gt hX)
  let e : Fin k ≃ ↥Full := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCard)).symm
  let κ (i : Fin k) := (e i).val
  have hInj : Function.Injective κ := fun _ _ he => e.injective (Subtype.ext he)
  have hMem (i : Fin k) : κ i ∈ Full := (e i).property
  have hGood (i : Fin k) : originalMovingPantsGood AC Cuts hg X S l R' ⟨κ i,hMem i⟩ :=
    ((mem_originalMovingGoodBin AC Cuts hg X S l R' (Icc 0 S) (κ i)).mp (by
      change κ i ∈ Good
      rw [hAll]
      exact hMem i)).2.2
  have hNonneg : 0 ≤ R' := by unfold R' edgeGoodRadius edgeRadius edgeTransition; positivity
  have hDis (i j : Fin k) (hij : i ≠ j) : T.disjoint (κ i) (κ j) :=
    originalMovingPantsGood_disjoint AC Cuts hg X S l R' hNonneg ⟨κ i,hMem i⟩ ⟨κ j,hMem j⟩
      (hGood i) (hInj.ne hij)
  have hType (i : Fin k) := ((H.mem_shortPlanar X 2 S (κ i)).mp (hMem i)).2
  choose U hU hN using hType
  obtain ⟨o,ho,_⟩ := T.orbit_partition X κ hInj (fun i => H.planar_simple _ _ (hU i)) hDis
  have hLeaf (i : Fin k) := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o) i (U i)
    ((T.planarSide_iff o X κ ho hg i (U i)).mp (hU i)) (hN i)
  choose leaf hLeaf _ using hLeaf
  have hLength (i : Fin k) := ((H.mem_shortPlanar X 2 S (κ i)).mp (hMem i)).1
  have hEnergy (i : Fin k) := (moving_edge_model_energy_iff_cutoff a c ha hc ht _
    (H.length_pos (κ i)).le).mpr (hLength i)
  have hDef (i : Fin k) : a*c^2 ≤ 1/4-modelEnergy (H.length (κ i)) := by linarith only [hEnergy i]
  have hRange : Set.range κ = ↑Full := by
    ext γ
    constructor
    · rintro ⟨i,rfl⟩
      exact hMem i
    · intro hγ
      obtain ⟨i,hi⟩ := e.surjective ⟨γ,hγ⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  exact ⟨o,κ,ho,leaf,hLeaf,hRange,hEnergy,
    source_original_K17_disjoint_trials_of_good_catalogue D M N FF hs03 T AC Cuts hg o X κ ho
      (B.regularity g n hs X) l leaf hLeaf S c a hc ha hDef hMem hGood⟩

/-- A lost original candidate contributes at least one to the exact
singleton rejected-tuple count. The window and radius are those of (K.17). -/
private theorem wp_originalK17DiscardSet_le {g n : ℕ} (hg : 2 ≤ g) (hs : WP.Stable g n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (ht : a*c^2 < 1/4) :
    wpProbability G g n (originalK17DiscardSet AC Cuts W (by omega) hs a c) ≤
      ∫⁻ X : G.Moduli g n (fun _ => 0),
        let S := edgeWaistCutoff a c
        let R := edgeGoodRadius g c
        let l := sourceLift W g n hs X
        (Nat.card {p : {p : OrderedTuple T (r:=1) X S // ∀ j, H.length (p.val.val j) ∈ Icc 0 S} //
          ∃ i, ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S l R
            ⟨p.val.val.val i,p.val.val.property.2 i⟩} : ℝ≥0∞) ∂wpProbability G g n := by
  let S := edgeWaistCutoff a c
  let R := edgeGoodRadius g c
  let l := sourceLift W g n hs
  let E := originalK17DiscardSet AC Cuts W (by omega : 1 ≤ g) hs a c
  have hE := measurableSet_originalK17DiscardSet AC Cuts W (by omega : 1 ≤ g) hs a c ha hc ht
  have hR : 0 ≤ R := by unfold R edgeGoodRadius edgeRadius edgeTransition; positivity
  let Z (X : G.Moduli g n (fun _ => 0)) := pantsEnergyCount H X (1/4-a*c^2)
  let Good (X : G.Moduli g n (fun _ => 0)) :=
    originalMovingGoodBin AC Cuts (by omega : 1 ≤ g) X S (l X) R (Icc 0 S)
  calc
    _ = ∫⁻ X, E.indicator 1 X ∂wpProbability G g n := (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ X, ((Z X - (Good X).card : ℕ) : ℝ≥0∞) ∂wpProbability G g n := by
      apply lintegral_mono
      intro X
      by_cases hX : X ∈ E
      · rw [indicator_of_mem hX]
        have hPos : 1 ≤ Z X - (Good X).card :=
          Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hX)
        change (1:ℝ≥0∞) ≤ ((Z X - (Good X).card : ℕ) : ℝ≥0∞)
        exact_mod_cast hPos
      · rw [indicator_of_notMem hX]
        exact zero_le
    _ = _ := by
      apply lintegral_congr
      intro X
      have hZ : windowCount T X S (fun _ : Fin 1 => Icc 0 S) = Z X :=
        moving_edge_one_window_eq_model_count T X ha hc ht
      exact congrArg (fun m : ℕ => (m : ℝ≥0∞))
        ((congrArg (fun m : ℕ => m - (Good X).card) hZ.symm).trans
          (original_singleton_K12_rejected_card AC Cuts hg X S R hR (Icc 0 S) (l X)))

/-- The exact (K.17) scale, including the displacement by one transition
width in the printed residual exponential. -/
theorem original_K17_cutoff_exponent {g : ℕ} {c : ℝ} (hc : 0 < c) :
    c*(edgeRadius g c-edgeTransition c) = 1+Real.sqrt (c*Real.log g) := by
  unfold edgeRadius edgeTransition
  field_simp [hc.ne']
  ring


/-- Both original radii are asymptotic to the same square-root scale
`sqrt (log g / c)` in the moving regime. The transition remains at
the separate exact scale `1/c`. -/
theorem original_K17_radius_sqrt_asymptotic (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    Tendsto (fun g => edgeRadius g (cuspScale g (n g)) /
      Real.sqrt (Real.log g/cuspScale g (n g))) atTop (𝓝 1) ∧
    Tendsto (fun g => edgeGoodRadius g (cuspScale g (n g)) /
      Real.sqrt (Real.log g/cuspScale g (n g))) atTop (𝓝 1) := by
  let c (g : ℕ) := cuspScale g (n g)
  let t (g : ℕ) := Real.sqrt (c g * Real.log g)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp hclog
  have hi : Tendsto (fun g => (t g)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hPos := (original_moving_log_waist_regime n hc hclog).1
  have hEq : ∀ᶠ g in atTop,
      edgeRadius g (c g)/Real.sqrt (Real.log g/c g) = 1+2*(t g)⁻¹ ∧
      edgeGoodRadius g (c g)/Real.sqrt (Real.log g/c g) = 1+3*(t g)⁻¹+c g*(t g)⁻¹ := by
    filter_upwards [hPos,ht.eventually (eventually_gt_atTop (0:ℝ)),eventually_ge_atTop (2:ℕ)]
      with g hC ht hg
    change 0 < c g at hC
    have hL : 0 ≤ Real.log (g:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤g by omega))
    have hNorm : Real.sqrt (Real.log g/c g) = t g/c g := by
      calc
        _ = Real.sqrt ((c g*Real.log g)/(c g)^2) := by
          congr 1
          field_simp [hC.ne']
        _ = t g / Real.sqrt ((c g)^2) := Real.sqrt_div (mul_nonneg hC.le hL) _
        _ = _ := by rw [Real.sqrt_sq hC.le]
    rw [hNorm]
    change (2+t g)/c g/(t g/c g) = 1+2*(t g)⁻¹ ∧
      ((2+t g)/c g+(c g)⁻¹+1)/(t g/c g) = 1+3*(t g)⁻¹+c g*(t g)⁻¹
    constructor <;> field_simp [hC.ne',ht.ne'] <;> ring
  have hRaw : Tendsto (fun g => 1+2*(t g)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hi.const_mul 2)
  have hGood : Tendsto (fun g => 1+3*(t g)⁻¹+c g*(t g)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds.add (hi.const_mul 3)).add (hc.mul hi))
  exact ⟨(tendsto_congr' (hEq.mono fun _ h => h.1)).mpr hRaw,
    (tendsto_congr' (hEq.mono fun _ h => h.2)).mpr hGood⟩

/-- The (K.12) probability bound at the (K.17) scales has exactly the
original mean as its factor and tends to zero in the printed regime. -/
theorem wp_original_K17_discard_probability
    (D : ClassicalBorderedSlices W) (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hMarked : ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hn : 2*1 ≤ n g),
      let hs : WP.Stable g (n g) := by unfold WP.Stable; omega
      let l := sourceLift W g (n g) hs
      ∃ Fs : ∀ o : PantsStarOrbit T g (n g) 1, ClassicalFixedBorderPantsSource AC Cuts W D o hg hn,
        (∀ o, MarkedCuffBorelReadout AC (B0:=B) o hg (Fs o).chartPoint l) ∧
        (∀ o (s : PositiveOldLengths 1) (τ : MarkedTwists s),
          MarkedCuffBorelReadout AC (B0:=B) o hg ((Fs o).glue s τ) l) ∧
        (∀ o (f : FixedBorderPantsPoint o → ℝ≥0∞), Measurable (f ∘ (Fs o).chartPoint) →
          Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
            ∑' κ : {κ : Fin 1 → H.Primitive g (n g) X // T.orbitMem o.val X κ}, f ⟨X,κ⟩))) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hs : WP.Stable g (n g)),
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := edgeGoodRadius g c
        E g = originalK17DiscardSet AC Cuts W (by omega) hs a c ∧
        MeasurableSet (E g) ∧
        wpProbability G g (n g) (E g) ≤
          ENNReal.ofReal (C*Real.exp (C*(S+R'+1))*(1+S+R')^C*(g:ℝ)^(-1/2:ℝ)) *
            ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
              (pantsEnergyCount H X (1/4-a*c^2) : ℝ≥0∞) ∂wpProbability G g (n g) := by
  let c (g : ℕ) := cuspScale g (n g)
  let S g := edgeWaistCutoff a (c g)
  let R g := edgeRadius g (c g)
  let width g := edgeTransition (c g)
  let R' g := edgeGoodRadius g (c g)
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (1/4-a*(c g)^2)
  let E (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if hg : 2 ≤ g then originalK17DiscardSet AC Cuts W (by omega)
      (by unfold WP.Stable; omega) a (c g) else ∅
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hNear := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hNear).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hN : ∀ᶠ g in atTop, 2*1 ≤ n g ∧ ((n g-1:ℕ):ℝ) ≤ Real.sqrt g := by
    have hNt := WP.V5.Spectral.ActualMovingTests.weak_moving_cusps_tendsto n hPos hLog
    filter_upwards [hNt.eventually (eventually_ge_atTop (2*1)),
      hc.eventually_lt_const (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (2:ℕ)]
      with g hn hc₁ hg
    have hG : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
    have hN₁ : (n g:ℝ) ≤ Real.sqrt g :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr hG)).mp hc₁ |>.le.trans_eq (one_mul _)
    exact ⟨hn,(by exact_mod_cast (Nat.sub_le (n g) 1) : ((n g-1:ℕ):ℝ) ≤ n g).trans hN₁⟩
  obtain ⟨C,hC,hBound⟩ := wp_original_marked_K12_relative_error AC Cuts W D RG MI 1 le_rfl
  let ε (g : ℕ) := ENNReal.ofReal (C*Real.exp (C*(S g+R' g+1))*(1+S g+R' g)^C*(g:ℝ)^(-1/2:ℝ))
  have hNonneg : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧ 0 ≤ width g := by
    filter_upwards [hPos,hSmall] with g hP ht
    refine ⟨(actual_waist_threshold_exact _ _ ha hP ht).1.le,?_,?_⟩
    · unfold R edgeRadius; positivity
    · unfold width edgeTransition; positivity
  have hRsub := (WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hclog).1
  have hLnonneg (g : ℕ) : 0 ≤ Real.log (g:ℝ) := by
    rcases Nat.eq_zero_or_pos g with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hRawSub : Tendsto (fun g => R g/Real.log (g:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (hNonneg.mono fun g h => div_nonneg h.2.1 (hLnonneg g)) ?_ hRsub
    exact hNonneg.mono (fun g h => div_le_div_of_nonneg_right (by
      change R g ≤ R g + width g + 1
      linarith [h.2.2]) (hLnonneg g))
  have hWidthSub : Tendsto (fun g => width g/Real.log (g:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (hNonneg.mono fun g h => div_nonneg h.2.2 (hLnonneg g)) ?_ hRsub
    exact hNonneg.mono (fun g h => div_le_div_of_nonneg_right (by
      change width g ≤ R g + width g + 1
      linarith [h.2.1]) (hLnonneg g))
  have hError : Tendsto ε atTop (𝓝 0) := by
    have h := fixed_positive_border_K11_bound_tendsto_zero S R width C hC hNonneg
      (moving_edge_waist_cutoff_sublog c hNear hLog a ha).tendsto_div_nhds_zero hRawSub hWidthSub
    simpa only [ε,R',R,width,edgeGoodRadius,show (-(1/2:ℝ))=(-1/2:ℝ) by norm_num] using h
  have hMean := moving_edge_full_model_mean T MI n hc hPos hLog a ha
  have hProduct : Tendsto (fun g => ε g * ∫⁻ X, (Z g X : ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul hError (Or.inr ENNReal.ofReal_ne_top) hMean (Or.inr ENNReal.zero_ne_top)
    simpa only [zero_mul] using h
  have hEvent : ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hs : WP.Stable g (n g)),
      E g = originalK17DiscardSet AC Cuts W (by omega) hs a (c g) ∧
      MeasurableSet (E g) ∧
      wpProbability G g (n g) (E g) ≤ ε g * ∫⁻ X, (Z g X : ℝ≥0∞) ∂wpProbability G g (n g) := by
    filter_upwards [hMarked,hN,hBound n hN,hPos,hSmall,hNonneg] with g hF hn hB hP ht hNon
    intro hg hs
    have hE : E g = originalK17DiscardSet AC Cuts W (by omega) hs a (c g) := by
      simp only [E,dite_eq_left hg]
    refine ⟨hE,hE ▸ measurableSet_originalK17DiscardSet AC Cuts W (by omega) hs a (c g) ha hP ht,?_⟩
    obtain ⟨Fs,hChart,hFibre,hFold⟩ := hF hg hn.1
    let J (_ : Fin 1) := Icc 0 (S g)
    let l := sourceLift W g (n g) hs
    have hB := hB hg hn.1 J (S g) (R' g) hNon.1
      (by unfold R' edgeGoodRadius; change 0 ≤ R g+width g+1; linarith [hNon.2.1,hNon.2.2])
      (fun _ => measurableSet_Icc) (fun _ => subset_rfl) l Fs hChart hFibre hFold
    simp_rw [show ∀ X : G.Moduli g (n g) (fun _ => 0), windowCount T X (S g) J = Z g X from
      fun X => moving_edge_one_window_eq_model_count T X ha hP ht] at hB
    rw [hE]
    exact (wp_originalK17DiscardSet_le AC Cuts W hg hs a (c g) ha hP ht).trans hB
  refine ⟨C,hC,E,?_,hEvent⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hProduct
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hEvent,eventually_ge_atTop (2:ℕ)] with g hg hG
  exact (hg hG (by unfold WP.Stable; omega)).2.2

end WP.V5.Stage1.LiteralCutTransplant
