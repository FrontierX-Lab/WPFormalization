import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapChambers
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarLimit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGramOrbit

/-! The nonstar moment on the original native score-marked surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Classical Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.EndpointWaists WP.V5.DenseGeometry
open WP.V5.Local.PositiveCutCount WP.V5.Stage1.PruningAttachment
open WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.DenseAllrCutCode

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

def nativePlanarRemainderWindowSum (k : Fin r → ℕ) (W : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑ o : GeneralPlanarRemainderOrbit T g n r k,
    trueShapeLengthSum A hc β (T.cut o.val.val) W F X

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- The weighted nonstar law uses the actual marked cut, with the same
fixed labels and original length coordinates as the rectangle moment. -/
theorem native_planar_remainder_weighted_window_law
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (k : Fin r → ℕ) (W : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let f := nativePlanarRemainderWindowSum A hc T β k W F
    let test := fun x => cutLengthTest r W x * F x
    Measurable f ∧ (∫⁻ X, f X ∂wpProbability G g n) =
      ∫⁻ X, generalPlanarRemainderWindowSum T g n r k test X ∂wpProbability G g n := by
  intro f test
  have ht : Measurable test := (cutLengthTest_measurable r W).mul hF
  have law := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hg
  have he (o : GeneralPlanarRemainderOrbit T g n r k) :
      Measurable (trueShapeLengthSum A hc β (T.cut o.val.val) W F) ∧
      (∫⁻ X, trueShapeLengthSum A hc β (T.cut o.val.val) W F X ∂G.wpMeasure g n (fun _=>0)) =
        ∫⁻ X, T.orbitSum o.val.val test X ∂G.wpMeasure g n (fun _=>0) := by
    let p := o.val.val
    have h := law hLabels h11 h20 r (T.cut p) (T.cut_stable p)
      (T.cut_connected p) (T.cut_euler p) W F hF
    refine ⟨h.1,?_⟩
    rw [h.2, MI.orbit_integral p hg h11 h20 test ht]
    congr 1
    simpa only [test, mul_assoc] using positive_box_kernel_eq r W
      (fun x => F x * ENNReal.ofReal ((T.cut p).volumeProduct G x))
  have hm (o : GeneralPlanarRemainderOrbit T g n r k) :=
    MI.orbitSum_measurable o.val.val test ht
  refine ⟨Finset.measurable_sum _ (fun o _ => (he o).1),?_⟩
  simp only [f,nativePlanarRemainderWindowSum,generalPlanarRemainderWindowSum,tsum_fintype]
  rw [lintegral_finsetSum _ (fun o _ => (he o).1), lintegral_finsetSum _ (fun o _ => hm o)]
  exact Finset.sum_congr rfl (fun o _ => by
    simp only [wpProbability,lintegral_smul_measure,smul_eq_mul,(he o).2])

include Slices MI in
theorem native_planar_remainder_score_window_law
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (k : Fin r → ℕ) (W : ℝ)
    (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (hW : ∀ i, I i ⊆ Icc 0 W) :
    let F := pantsWindowTest I
    let f := nativePlanarRemainderWindowSum A hc T β k W F
    Measurable f ∧ (∫⁻ X, f X ∂wpProbability G g n) =
      ∫⁻ X, generalPlanarRemainderWindowSum T g n r k F X ∂wpProbability G g n := by
  intro F f
  have h := native_planar_remainder_weighted_window_law A hc T β W₀ Slices MI
    hg hLabels h11 h20 k W F (pantsWindowTest_measurable I hI)
  have htest : (fun x : Fin r → ℝ => cutLengthTest r W x * F x) = F := by
    funext x
    rw [cutLengthTest_eq_pantsWindowTest]
    by_cases hx : ∀ i, x i ∈ I i
    · have hbox (i : Fin r) : x i ∈ Icc 0 W := hW i (hx i)
      simp [F, pantsWindowTest, hx, hbox]
    · simp [F, pantsWindowTest, hx]
  exact htest ▸ h

variable (X : G.Moduli g n (fun _=>0)) (t : ℝ) (marks : Set ℝ) (a b : ℝ)
local notation "B" => A.model g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local notation "C" => NativeScoreCapCandidates A hc T β X t marks
local notation "S" => nativeScoreCapPlanarLabels A hc T β X t marks
local notation "R" => nativeScoreCapNestedPairs A hc T β X t marks
local notation "J" => CapStarAllocation g n 2 (fun _ => a) (fun _ => b)
local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface

private theorem signed_path_nonstar (hg : 1 ≤ g) (o : T.Orbit g n 2)
    (f : Fin 2 → Finset (Fin n)) (hSide : ∀ i, (T.cut o).PlanarSide i (f i))
    (hNested : f 1 ⊂ f 0) (hNonempty : (f 1).Nonempty)
    {k : Fin 2 → ℕ} (hCard : ∀ i, (f i).card = k i) :
    (⟨o,fun i => ⟨f i,hSide i,hCard i⟩⟩ : GeneralPlanarOrbit T g n 2 k) ∉
      range (generalPlanarStarOrbitEmbedding T g n 2 k) := by
  rintro ⟨p,hp⟩
  have hop : p.val = o := congrArg Subtype.val hp
  clear hp
  let F := generalPlanarOrbitLabel T p
  have hP (i : Fin 2) : (T.cut o).PlanarSide i (F.labelSet i) := by
    rw [←hop]
    exact ((generalPlanarOrbitLabelIso T p).planarSide i _).mp
      (generalPlanarStarCut_planarSide g n 2 k F i)
  choose U hU hgU hCU using hSide
  choose V hV hgV hCV using hP
  have hUV : U = V :=
    (orbitPlanarSides_eq_of_planar T hg o U hU hgU).symm.trans
      (orbitPlanarSides_eq_of_planar T hg o V hV hgV)
  have hC (i : Fin 2) : f i = F.labelSet i :=
    (hCU i).symm.trans ((congrArg (T.cut o).cuspSet (congrFun hUV i)).trans (hCV i))
  obtain ⟨u,hu⟩ := hNonempty
  exact Finset.disjoint_left.mp (F.labelSet_disjoint (show (0 : Fin 2) ≠ 1 by decide))
    (hC 0 ▸ (Finset.ssubset_iff_subset_ne.mp hNested).1 hu) (hC 1 ▸ hu)

private abbrev NativeScoreRemainderWindows (W : ℝ) (j : J)
    (o : GeneralPlanarRemainderOrbit T g n 2 (fun i => (j i).val + 2)) :=
  {σ : Window B 2 W //
    Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val.val)) ∧
    ∀ i, (B).curves.length (σ.val i) ∈
      capStarScoreWindow P g n 2 (fun q => (j q).val) (fun _ => 0) (fun _ => t) i}

private theorem native_remainder_card_eq (W : ℝ) (j : J) :
    (Fintype.card (Σ o, NativeScoreRemainderWindows A hc T β X t a b W j o) : ℝ≥0∞) =
      nativePlanarRemainderWindowSum A hc T β (fun i => (j i).val + 2) W
        (pantsWindowTest (capStarScoreWindow P g n 2 (fun i => (j i).val)
          (fun _ => 0) (fun _ => t))) X := by
  rw [Fintype.card_sigma, Nat.cast_sum, nativePlanarRemainderWindowSum]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeLengthSum
  rw [tsum_fintype, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [pantsWindowTest]
  split_ifs <;> simp_all

/-- Every original native nesting pair contributes to the original
nonstar score moment with the same two waists, in outer--inner order. -/
theorem native_score_nesting_le_remainder (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (hMark : marks ⊆ Ioc a b)
    (hLen : ∀ s : C, (B).curves.length (s.2.2.val.val 0) ≤ W) :
    ((R).card : ℝ≥0∞) ≤ ∑ j : J,
      nativePlanarRemainderWindowSum A hc T β (fun i => (j i).val + 2) W
        (pantsWindowTest (capStarScoreWindow P g n 2 (fun i => (j i).val)
          (fun _ => 0) (fun _ => t))) X := by
  have hinj : Function.Injective (fun s : C => s.2.2.val.val 0) :=
    native_score_cap_waist_injective A hc T β hg X t marks
  let witnesses := Σ j : J, Σ o, NativeScoreRemainderWindows A hc T β X t a b W j o
  have hwitness (q : ↥(R)) :
      ∃ d : witnesses, d.2.2.val.val = ![q.val.1.2.2.val.val 0,q.val.2.2.2.val.val 0] := by
    let u : Fin 2 → C := ![q.val.1,q.val.2]
    have hNested : S (u 1) ⊂ S (u 0) := (Finset.mem_filter.mp q.property).2
    have hne : u 0 ≠ u 1 := fun h => (Finset.ssubset_iff_subset_ne.mp hNested).2
      (congrArg S h.symm)
    have hu : Function.Injective u := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    let σ := nativeScoreCapWindow A hc T β X t marks hg W hW u hu (fun i => hLen (u i))
    obtain ⟨o,hI,_⟩ := exists_unique_catalogue A T hc X (β X) σ
    let j : J := fun i => ⟨(u i).1.val, by
      have hm := (u i).1.property
      simp only [capScoreMarkIndices, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1,hMark hm.2⟩⟩
    have hs (i : Fin 2) : (T.cut o).PlanarSide i (S (u i)) :=
      (hI.some.planarSide i _).mp
        (native_score_cap_pair_planar_sides A hc T β X t marks hg W hW u hu (fun i => hLen (u i)) i)
    have hCard (i : Fin 2) : (S (u i)).card = (j i).val + 2 :=
      native_score_cap_planar_labels_card A hc T β X t marks hg (u i)
    have hnon : (S (u 1)).Nonempty := Finset.card_pos.mp (by rw [hCard]; omega)
    let d : GeneralPlanarRemainderOrbit T g n 2 (fun i => (j i).val + 2) :=
      ⟨⟨o,fun i => ⟨S (u i),hs i,hCard i⟩⟩,signed_path_nonstar T hg o (S ∘ u) hs hNested hnon hCard⟩
    refine ⟨⟨j,d,⟨σ, hI,?_⟩⟩,?_⟩
    · intro i
      let e := primitiveEquiv (B).surface (hc g n X) (B).curves l
      have hpos : 0 < (B).curves.length (σ.val i) := by
        rw [←primitiveEquiv_length (B).surface (hc g n X) (B).curves l]
        exact Classes.length_pos (l).group (e (σ.val i))
      have hle := (u i).2.2.val.property.2.2.2 (0 : Fin 1)
      exact ⟨by simpa [capScoreRadius] using hpos,hle⟩
    · funext i
      fin_cases i <;> rfl
  choose f hf using hwitness
  have hInj : Function.Injective f := by
    intro x y h
    have hTuple := (hf x).symm.trans ((congrArg (fun d : witnesses => d.2.2.val.val) h).trans (hf y))
    exact Subtype.ext (Prod.ext (hinj (congrFun hTuple 0)) (hinj (congrFun hTuple 1)))
  have hh : (R).card ≤ Fintype.card witnesses := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hInj
  refine (Nat.cast_le (α := ℝ≥0∞)).mpr hh |>.trans_eq ?_
  change (Fintype.card (Σ j : J, Σ o, NativeScoreRemainderWindows A hc T β X t a b W j o) : ℝ≥0∞) = _
  rw [Fintype.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun j _ => native_remainder_card_eq A hc T β X t a b W j)

include Slices MI in
/-- The genuine WP probability that the original compact score window
contains a nested native pair is bounded by the integrated nonstar
moment. The bound also applies before measurability of the event is used. -/
theorem native_score_nesting_probability_le (Col : CollarGeometry G H T)
    (hg : 2 ≤ g) (hn : 2 ≤ n) (hLabels : SourceLabelsAgree A hc β W₀
      (show WP.Stable g n by unfold WP.Stable; omega))
    (W : ℝ) (hW : W < 2*epsilon) (hW' : W < 2*Real.arsinh 1)
    (hMark : marks ⊆ Ioc a b)
    (hLen : ∀ Y (s : NativeScoreCapCandidates A hc T β Y t marks),
      (A.model g n Y).curves.length (s.2.2.val.val 0) ≤ W)
    (hSub : ∀ (j : J) i, capStarScoreWindow P g n 2 (fun q => (j q).val)
      (fun _ => 0) (fun _ => t) i ⊆ Icc 0 W) :
    wpProbability G g n {Y | 0 < (nativeScoreCapNestedPairs A hc T β Y t marks).card} ≤
      ENNReal.ofReal (remainderCapRectangleMoment H T g n 2
        (fun _ => 0) (fun _ => t) (fun _ => a) (fun _ => b)) := by
  let I (j : J) := capStarScoreWindow P g n 2 (fun q => (j q).val)
    (fun _ => 0) (fun _ => t)
  let k (j : J) := fun i => (j i).val + 2
  let F (j : J) := nativePlanarRemainderWindowSum A hc T β (k j) W (pantsWindowTest (I j))
  let Q (j : J) := generalPlanarRemainderWindowSum T g n 2 (k j) (pantsWindowTest (I j))
  let μ := wpProbability G g n
  let _ : IsFiniteMeasure μ := wpProbability_isFinite G g n
  have hI (j : J) (i : Fin 2) : MeasurableSet (I j i) := measurableSet_Ioc
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have hLaw (j : J) :=
    native_planar_remainder_score_window_law A hc T β W₀ Slices MI hs hLabels
      (by intro h; have := congrArg Prod.fst h; change g = 1 at this; omega)
      (by intro h; have := congrArg Prod.snd h; change n = 0 at this; omega)
      (k j) W (I j) (hI j) (hSub j)
  have hNotTop (j : J) (Y : G.Moduli g n (fun _=>0)) : Q j Y ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (generalPlanar_remainder_le_count H T Col
      (by omega) Y (k j) W hW' (I j) (hSub j))
  have hReal (j : J) : ENNReal.ofReal (∫ Y, (Q j Y).toReal ∂μ) = ∫⁻ Y, Q j Y ∂μ := by
    have hMem := generalPlanarRemainderWindowSum_memLp H T Col MI (by omega)
      (k j) W hW' (I j) (hI j) (hSub j) μ 1
    have hInt : Integrable (fun Y => (Q j Y).toReal) μ := memLp_one_iff_integrable.mp hMem
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr (fun Y => ENNReal.ofReal_toReal (hNotTop j Y))
  calc
    μ {Y | 0 < (nativeScoreCapNestedPairs A hc T β Y t marks).card} ≤
        ∫⁻ Y, ∑ j : J, F j Y ∂μ := by
      apply meas_le_lintegral₀ (Finset.measurable_sum _ (fun j _ => (hLaw j).1)).aemeasurable
      intro Y hY
      simpa only [Nat.cast_one] using ((Nat.cast_le (α := ℝ≥0∞)).mpr (show
        1 ≤ (nativeScoreCapNestedPairs A hc T β Y t marks).card from hY)).trans
          (native_score_nesting_le_remainder A hc T β Y t marks a b (by omega) W hW hMark (hLen Y))
    _ = ∑ j : J, ∫⁻ Y, F j Y ∂μ :=
      lintegral_finsetSum _ (fun j _ => (hLaw j).1)
    _ = ∑ j : J, ENNReal.ofReal (∫ Y, (Q j Y).toReal ∂μ) :=
      Finset.sum_congr rfl (fun j _ => (hLaw j).2.trans (hReal j).symm)
    _ = _ := by
      unfold remainderCapRectangleMoment
      exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg (fun _ => ENNReal.toReal_nonneg))).symm

include Slices MI in
/-- In P.3, actual native nesting in the fixed score prefix and original
compact mark band disappears in WP probability. -/
theorem native_subcubic_score_nesting_tendsto_zero
    (Col : CollarGeometry G H T) (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (labels : ∀ g, ∀ Y : G.Moduli g (ng g) (fun _=>0), Fin (ng g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (ng g) Y).surface).group)
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgree A hc (labels g) W₀ hs)
    (R₀ : ℝ) (hR : 0 ≤ R₀) :
    Tendsto (fun g => wpProbability G g (ng g) {Y |
      0 < (nativeScoreCapNestedPairs A hc T (labels g) Y R₀ (Icc 1 2)).card}) atTop (𝓝 0) := by
  let L g := R₀*2/(denseEpsilon g (ng g)*denseS P g (ng g))
  let U g := remainderCapRectangleMoment H T g (ng g) 2
    (fun _ => 0) (fun _ => R₀) (fun _ => 1/2) (fun _ => 2)
  have hU : Tendsto U atTop (𝓝 0) :=
    remainderCapRectangleMoment_varying_windows_tendsto_zero T Col MI ng hn hsub 2
      (fun _ _ => 0) (fun _ _ => R₀) (fun _ _ => 1/2) (fun _ _ => 2)
      R₀ 2 (1/2) hR (by norm_num) (by norm_num) (fun _ _ => le_rfl)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have htop : Tendsto (fun g => ENNReal.ofReal (U g)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hU
  have hL : Tendsto L atTop (𝓝 0) := subcubic_physical_waist_zero P ng hn hsub R₀ 2
  have hδ : 0 < (2:ℝ)*epsilon := by norm_num [epsilon]
  have hδ' : 0 < 2*Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hL.eventually_lt_const hδ, hL.eventually_lt_const hδ',
    eventually_ge_atTop (2:ℕ), (dense_cusps_tendsto ng hn).eventually_ge_atTop 2]
    with g hL₁ hL₂ hg hn₂
  have hpos := dense_parameters_positive P g (ng g) (by omega) hn₂
  have hbound (j : ℕ) (hm : capMark g (ng g) (j+2) ≤ 2) :
      capScoreRadius P g (ng g) (j+2) R₀ ≤ L g := by
    have he := hpos.2.1
    have hS := hpos.2.2.2.2
    have heq : capScoreRadius P g (ng g) (j+2) R₀ =
        R₀*capMark g (ng g) (j+2)/(denseEpsilon g (ng g)*denseS P g (ng g)) := by
      unfold capScoreRadius capMark
      field_simp [he.ne', hS.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hR) (mul_pos he hS).le
  refine native_score_nesting_probability_le A hc T (labels g) W₀ Slices MI R₀
    (Icc 1 2) (1/2) 2 Col hg hn₂ (hLabels g _) (L g) hL₁ hL₂ ?_ ?_ ?_
  · intro x hx
    exact ⟨(show (1:ℝ)/2 < 1 by norm_num).trans_le hx.1,hx.2⟩
  · intro Y s
    have hmark := s.1.property
    simp only [capScoreMarkIndices, Finset.mem_filter] at hmark
    exact (s.2.2.val.property.2.2.2 (0 : Fin 1)).trans (hbound _ hmark.2.2)
  · intro j i x hx
    have hlow : 0 < x := by
      simpa only [capStarScoreWindow, mem_Ioc, capScoreRadius, zero_mul, zero_div] using hx.1
    exact ⟨hlow.le, hx.2.trans (hbound _ (valid_cap_mark j i).2)⟩

end WP.V5.DenseCapCount
