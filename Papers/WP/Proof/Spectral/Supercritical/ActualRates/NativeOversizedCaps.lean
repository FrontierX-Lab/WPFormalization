import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSize
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapCardinality
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailAsymptotics

/-! The logarithmic cusp-budget event of Lemma L.2 on actual native caps. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
open Filter Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.DenseCapCount WP.V5.RawFibre
open WP.V5.Stage1.TrueCutExpectation
open WP.V5.DenseGeometry WP.V5.EndpointCuts WP.V5.EndpointWaists WP.V5.Stage1.SinglePlanar

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n : ℕ}

local notation "WP₀" => G.Moduli g n (fun _ => 0)
local notation "B" X:max => A.model g n X
local notation "l" X:max => chosenSourceLift (BorderedGeometry.surface (B X))

/-- Exactly the native one-waist planar caps above the prescribed cusp
budget, with the original geometric length window. -/
def nativeOversizedCapCount (hs : WP.Stable g n) (K δ : ℝ) (X : WP₀) : ℝ≥0∞ :=
  ∑ k ∈ qLongWaistTypes n K, nativePlanarStarWindowCount A hc T (sourceCuspEquiv W₀ g n hs)
    (fun _ : Fin 1 => k) δ X

/-- The geometric event is defined on the actual cut, using precisely
its original planar-side cusp labels. -/
def nativeOversizedCapEvent (hs : WP.Stable g n) (K δ : ℝ) : Set WP₀ :=
  {X | ∃ σ : Window (B X) 1 δ, ∃ S : Finset (Fin n),
    (descriptor (B X) (hc g n X) (l X) (sourceCuspEquiv W₀ g n hs X) σ).PlanarSide 0 S ∧
      K < (S.card:ℝ)}

private theorem native_oversized_cap_event_eq_positive_count (hg : 1 ≤ g)
    (hs : WP.Stable g n) (K δ : ℝ) :
    nativeOversizedCapEvent A hc W₀ hs K δ = {X | 0 < nativeOversizedCapCount A hc T W₀ hs K δ X} := by
  ext X
  let β := sourceCuspEquiv W₀ g n hs
  let D (σ : Window (B X) 1 δ) := descriptor (B X) (hc g n X) (l X) (β X) σ
  let C (k : ℕ) := NativePlanarStarCandidates A hc T β δ X (fun _ : Fin 1 => k)
  change (∃ σ : Window (B X) 1 δ, ∃ S : Finset (Fin n), (D σ).PlanarSide 0 S ∧ K < (S.card:ℝ)) ↔ _
  unfold nativeOversizedCapCount
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨σ,S,hS,hK⟩
    obtain ⟨o,ho,_⟩ := exists_unique_catalogue A T hc X (β X) σ
    have hPlanar : (T.cut o).PlanarSide 0 S := (ho.some.planarSide 0 S).mp hS
    let p : GeneralPlanarStarOrbit T g n 1 (fun _ => S.card) :=
      ⟨o,one_edge_exists_generalPlanarStar_iso (T.cut o) hg rfl _ (T.cut_connected o) (T.cut_euler o)
        (fun j => Fin.eq_zero j ▸ ⟨S,hPlanar,rfl⟩)⟩
    let c : C S.card := ⟨p,σ,ho⟩
    have hMin : 2 ≤ S.card := by
      let e := generalPlanarOrbitLabelIso T p
      let j := (0:Fin 1).succ
      have h := T.cut_stable p.val (e.vertexEquiv j)
      rw [e.genus_eq,←e.boundaryCount_eq] at h
      rw [generalPlanarStarCut_leaf_boundaryCount] at h
      have hz : (generalPlanarStarCut g n 1 (fun _ => S.card) (generalPlanarOrbitLabel T p)).genus j = 0 := by
        simp [generalPlanarStarCut,j]
      rw [hz] at h
      change Stable 0 (S.card+1) at h
      unfold Stable at h
      omega
    have hMax : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    refine ⟨S.card,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hMin,hMax⟩,hK⟩,?_⟩
    rw [native_planar_star_window_count_eq_card]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨c⟩)
  · rintro ⟨k,hk,hpos⟩
    rw [native_planar_star_window_count_eq_card] at hpos
    have hCard : 0 < Fintype.card (C k) := by exact_mod_cast hpos
    obtain ⟨⟨o,σ,hσ⟩⟩ := Fintype.card_pos_iff.mp hCard
    obtain ⟨S,hS,hc⟩ := generalPlanarStarOrbit_typed T g n 1 (fun _ => k) o 0
    refine ⟨σ,S,(hσ.some.planarSide 0 S).mpr hS,?_⟩
    rw [hc]
    exact (Finset.mem_filter.mp hk).2

include MI Slices in
/-- The native oversized-cap count is Borel and its WP mean is exactly
the paper's cap-count mean. The equality is at the integrated level. -/
theorem native_oversized_cap_count_lintegral_eq (hg : 3 ≤ g)
    (hs : WP.Stable g n) (K δ : ℝ) :
    Measurable (nativeOversizedCapCount A hc T W₀ hs K δ) ∧
      (∫⁻ X, nativeOversizedCapCount A hc T W₀ hs K δ X ∂wpProbability G g n) =
        ∫⁻ X, (qOversizedCapCount H X K δ:ℝ≥0∞) ∂wpProbability G g n := by
  let β := sourceCuspEquiv W₀ g n hs
  have h11 : (g,n) ≠ (1,1) := fun h => by have hh := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have hh := congrArg Prod.fst h; omega
  have hLaw (k : ℕ) := native_one_waist_window_count_law A hc T β W₀ Slices MI
    hs (by omega) (sourceCuspEquiv_labels W₀ g n hs) h11 h20 k δ
  unfold nativeOversizedCapCount qOversizedCapCount
  refine ⟨Finset.measurable_sum _ (fun k _ => (hLaw k).1),?_⟩
  simp only [Nat.cast_sum]
  rw [lintegral_finsetSum _ (fun k _ => (hLaw k).1)]
  have hMeas (k : ℕ) : Measurable (fun X : WP₀ => (H.planarCount X k δ:ℝ≥0∞)) :=
    (measurable_of_countable (fun a : ℕ => (a:ℝ≥0∞))).comp (H.measurable_planarCount g n k δ)
  rw [lintegral_finsetSum _ (fun k _ => hMeas k)]
  exact Finset.sum_congr rfl (fun k _ => (hLaw k).2)

include MI Slices in
/-- The original physical oversized event is Borel and its probability
    is bounded by the genuine cut count expectation. -/
theorem native_oversized_cap_probability_le_lintegral (hg : 3 ≤ g)
    (hs : WP.Stable g n) (K δ : ℝ) :
    MeasurableSet (nativeOversizedCapEvent A hc W₀ hs K δ) ∧
      wpProbability G g n (nativeOversizedCapEvent A hc W₀ hs K δ) ≤
        ∫⁻ X, nativeOversizedCapCount A hc T W₀ hs K δ X ∂wpProbability G g n := by
  let F := nativeOversizedCapCount A hc T W₀ hs K δ
  have hLaw := native_oversized_cap_count_lintegral_eq A hc T MI W₀ Slices hg hs K δ
  rw [native_oversized_cap_event_eq_positive_count A hc T W₀ (by omega) hs K δ]
  refine ⟨measurableSet_lt measurable_const hLaw.1,?_⟩
  apply meas_le_lintegral₀ hLaw.1.aemeasurable
  intro X hX
  let N := ∑ k ∈ qLongWaistTypes n K, Fintype.card
    (NativePlanarStarCandidates A hc T (sourceCuspEquiv W₀ g n hs) δ X (fun _ : Fin 1 => k))
  have hNat : F X = (N:ℝ≥0∞) := by
    simp only [F,N,nativeOversizedCapCount,native_planar_star_window_count_eq_card,Nat.cast_sum]
  change 0 < F X at hX
  change 1 ≤ F X
  rw [hNat] at hX ⊢
  have hpos : 0 < N := by exact_mod_cast hX
  exact_mod_cast (show 1 ≤ N from hpos)

include MI Slices in
/-- The actual short cap above the cusp budget is Borel and obeys the
original exponential first-moment bound from Lemma L.2. -/
theorem original_native_oversized_cap_probability_bound :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧ ∀ g n : ℕ, 3 ≤ g → 2 ≤ n →
      A₀ ≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ) → ∀ (hs : WP.Stable g n) (K δ : ℝ),
      0 ≤ K → δ ∈ Icc (0:ℝ) 1 →
      MeasurableSet (nativeOversizedCapEvent A hc W₀ hs K δ) ∧
        wpProbability G g n (nativeOversizedCapEvent A hc W₀ hs K δ) ≤ ENNReal.ofReal
          (C * (primitivePlanarEffectiveScale g n * δ^2 * Real.exp (-denseEpsilon g n*K/2))) := by
  obtain ⟨A₀,C,hA,hC,hMean⟩ := qOversizedCap_count_mean_bound_effective_scale H T MI
  refine ⟨A₀,C,hA,hC,?_⟩
  intro g n hg hn hsize hs K δ hK hδ
  let μ := wpProbability G g n
  let F := nativeOversizedCapCount A hc T W₀ hs K δ
  have hLaw := native_oversized_cap_count_lintegral_eq A hc T MI W₀ Slices hg hs K δ
  have hOld : Integrable (fun X : G.Moduli g n (fun _ => 0) => (qOversizedCapCount H X K δ:ℝ)) μ := by
    simp only [qOversizedCapCount,Nat.cast_sum]
    exact integrable_finsetSum _ (fun k _ => single_planar_integrable G T MI (by omega) k δ)
  have hOldMean := ofReal_integral_eq_lintegral_ofReal hOld (Eventually.of_forall
    (fun X : G.Moduli g n (fun _ => 0) => Nat.cast_nonneg (qOversizedCapCount H X K δ)))
  simp only [ENNReal.ofReal_natCast] at hOldMean
  obtain ⟨hm,hProb⟩ := native_oversized_cap_probability_le_lintegral A hc T MI W₀ Slices hg hs K δ
  refine ⟨hm,?_⟩
  calc
    _ ≤ ∫⁻ X, F X ∂μ := hProb
    _ = _ := hLaw.2.trans hOldMean.symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hMean g n (by omega) hn hsize K δ hK hδ)

include MI Slices in
/-- Lemma L.2's original logarithmic cusp-budget bound on the same native
short cuts. The exact physical exceptional event has probability tending
to zero under the bounded-density hypotheses. -/
theorem original_native_short_cap_logarithmic_budget_high_probability
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀,
      let K g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.1
      let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, ∀ hs : WP.Stable g (n g), Bad g = nativeOversizedCapEvent A hc W₀ hs (K g) (δ g) := by
  obtain ⟨x₀,hx₀,hx⟩ := (super_compact_weight_tail P).1 M hM
  let ε₀ := 1-x₀/xCritical
  have hε₀ : 0 < ε₀ := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx₀.2)
  refine ⟨4/ε₀,by positivity,?_⟩
  intro C_M hC_M K δ
  let q g := primitivePlanarEffectiveScale g (n g)
  have hCM : 0 < C_M := (show 0 < 4/ε₀ by positivity).trans_le hC_M
  have hCM' := (div_le_iff₀ hε₀).mp hC_M
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hT := pants_fast_cusps_tendsto_atTop n hn
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ,supercriticalCutoffs,q]; rw [neg_div])
  obtain ⟨A₀,C,hA,hC,hProb⟩ := original_native_oversized_cap_probability_bound A hc T MI W₀ Slices
  have st (g : ℕ) (hg : 3 ≤ g) : WP.Stable g (n g) := by unfold WP.Stable; omega
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if h : 3 ≤ g then nativeOversizedCapEvent A hc W₀ (st g h) (K g) (δ g) else ∅
  have hEq (g : ℕ) (hg : 3 ≤ g) (s : WP.Stable g (n g)) :
      Bad g = nativeOversizedCapEvent A hc W₀ s (K g) (δ g) := by
    unfold Bad
    split_ifs
    rfl
  have hMeas (g : ℕ) : MeasurableSet (Bad g) := by
    by_cases hg : 3 ≤ g
    · rw [hEq g hg (st g hg),native_oversized_cap_event_eq_positive_count A hc T W₀ (by omega)]
      exact measurableSet_lt measurable_const
        (native_oversized_cap_count_lintegral_eq A hc T MI W₀ Slices hg (st g hg) (K g) (δ g)).1
    · unfold Bad
      split_ifs
      exact MeasurableSet.empty
  have hLim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
    (tendsto_atTop_add_const_right _ 2 hQ)).const_mul C
  rw [mul_zero] at hLim
  refine ⟨Bad,hMeas,squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hLim,
    (eventually_ge_atTop 3).mono (fun g hg => hEq g hg)⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),hT.eventually_ge_atTop 2,hDensity,
    primitive_planar_size_eventually n hT A₀,hQ.eventually_gt_atTop 0,
    hδ.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
    with g hg hn₂ hD hsize hq hδ₁
  have hδ₀ : 0 ≤ δ g := Real.rpow_nonneg hq.le _
  have hlog : 0 ≤ Real.log (q g+2) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ K g := mul_nonneg hCM.le hlog
  have hEps : ε₀ ≤ denseEpsilon g (n g) := by
    unfold denseEpsilon ε₀
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (hx g (n g) (by omega) (by omega) hD).2
      Analysis.xCritical_pos_parameter.le
  have hexp : Real.exp (-denseEpsilon g (n g)*K g/2) ≤ ((q g+2)^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(2*Real.log (q g+2))) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hEps hCM.le
        have hge : 2 ≤ denseEpsilon g (n g)*C_M/2 := by linarith
        have hh := mul_le_mul_of_nonneg_right hge hlog
        change -denseEpsilon g (n g)*(C_M*Real.log (q g+2))/2 ≤ _
        linarith only [hh]
      _ = _ := by
        rw [show (2:ℝ)*Real.log (q g+2) = Real.log ((q g+2)^2) by rw [Real.log_pow]; norm_num,
          Real.exp_neg,Real.exp_log (by positivity)]
  have hδ₂ : (δ g)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ₀ hδ₁.le 2
  have hnum : C*(q g*(δ g)^2*Real.exp (-denseEpsilon g (n g)*K g/2)) ≤ C*(q g+2)⁻¹ := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ ((q g+2)*1)*((q g+2)^2)⁻¹ :=
        mul_le_mul (mul_le_mul (by linarith) hδ₂ (sq_nonneg _) (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
      _ = _ := by field_simp
  rw [hEq g hg (st g hg)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((hProb g (n g) hg hn₂ hsize (st g hg) (K g) (δ g) hK ⟨hδ₀,hδ₁.le⟩).2.trans
      (ENNReal.ofReal_le_ofReal hnum))).trans_eq (ENNReal.toReal_ofReal (by positivity))

end WP.V5.Stage1.SupercriticalActualRates
