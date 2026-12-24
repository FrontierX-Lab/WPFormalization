import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeRetainedPairMean
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarLimit
import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset

/-! The fixed nonstar shape bound of P.1 on the original WP sample. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Classical _root_.Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.EndpointWaists WP.V5.DenseAllrCutCode
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.Local.PositiveCutCount WP.V5.AnnularMean
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.SourceCuspLabels

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)

/-- Count the original ordered score-window cuts of the specified rooted shape,
    retaining their genuine marked chamber decomposition and their waist lengths. -/
def nativeCapRemainderShapeCount (hg : 1 ≤ g) (q : RootedCutShape r)
    (s t a b : Fin r → ℝ) (L : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ p ∈ (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
    (fun p => (capRemainderCode T hg p).1 = q),
    trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W₀ g n) β (T.cut p.2.val.val) L
      (pantsWindowTest (capStarScoreWindow P g n r (fun i => (p.1 i).val) s t)) X

variable (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
theorem native_cap_remainder_shape_lintegral_eq
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (q : RootedCutShape r) (s t a b : Fin r → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hN : ∀ j : CapStarAllocation g n r a b, (∑ i, ((j i).val+2)) < n)
    (hbox : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    let hg₁ : 1 ≤ g := by omega
    let f := nativeCapRemainderShapeCount A hc T W₀ β hg₁ q s t a b L
    Measurable f ∧ (∫⁻ X, f X ∂wpProbability G g n) =
      ENNReal.ofReal (∑ p ∈ (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
        (fun p => (capRemainderCode T hg₁ p).1 = q),
        generalPlanarRemainderMomentTerm T p.2
          (capStarScoreWindow P g n r (fun i => (p.1 i).val) s t)) := by
  intro hg₁ f
  let E := (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
    (fun p => (capRemainderCode T hg₁ p).1 = q)
  let I (p : CapRemainderCatalog T g n r a b) := capStarScoreWindow P g n r (fun i => (p.1 i).val) s t
  let F (p : CapRemainderCatalog T g n r a b) := pantsWindowTest (I p)
  let N (p : CapRemainderCatalog T g n r a b) :=
    trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W₀ g n) β (T.cut p.2.val.val) L (F p)
  have hStable : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have hh := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have hh := congrArg Prod.snd h; omega
  have hMass : (G.wpMeasure g n (fun _ => 0) univ).toReal = volumeModel P g n :=
    WP.Geometry.cuspVolume_eq_volumeModel P G g n hStable
  have hMass0 : G.wpMeasure g n (fun _ => 0) univ ≠ 0 := by
    have hPos := diagonal_volume_pos_nonempty P g n (by omega) hStable
    intro hz
    simpa [hz] using hPos.trans_eq hMass.symm
  have hLaw (p : CapRemainderCatalog T g n r a b) :
      Measurable (N p) ∧ (∫⁻ X, N p X ∂wpProbability G g n) =
        ENNReal.ofReal (generalPlanarRemainderMomentTerm T p.2 (I p)) := by
    let o := p.2.val.val
    have hF : Measurable (F p) := pantsWindowTest_measurable (I p) (fun _ => measurableSet_Ioc)
    obtain ⟨hm,hLaw⟩ := actual_shape_length_weighted_integral A hc T MI W₀ Slices β hStable hLabels
      h11 h20 o L (F p) hF
    have he : (fun x : Fin r → ℝ => cutLengthTest r L x * F p x) = F p := by
      funext x
      rw [cutLengthTest_eq_pantsWindowTest]
      by_cases hx : ∀ i, x i ∈ I p i
      · have hX (i : Fin r) : x i ∈ Icc 0 L := hbox p.1 i (hx i)
        simp [F,pantsWindowTest,hx,hX]
      · simp [F,pantsWindowTest,hx]
    rw [he,MI.orbit_integral o hStable h11 h20 (F p) hF] at hLaw
    change (∫⁻ X, N p X ∂G.wpMeasure g n (fun _ => 0)) =
      T.coefficient o * generalPlanarCutWindowIntegral (G := G) (T.cut o) (I p) at hLaw
    refine ⟨hm,?_⟩
    rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hLaw]
    have hCut := generalPlanarRemainder_cut_integral_ne_top T hg₁ (hN p.1) p.2 (I p) L hL (hbox p.1)
    have hCoeff := ne_top_of_le_ne_top ENNReal.one_ne_top (multicurve_coefficient_le_one T o)
    have hFinite := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hMass0) (ENNReal.mul_ne_top hCoeff hCut)
    rw [← ENNReal.ofReal_toReal hFinite]
    congr 1
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,hMass,generalPlanarRemainderMomentTerm]
    ring
  have hm (p : CapRemainderCatalog T g n r a b) := (hLaw p).1
  refine ⟨Finset.measurable_sum _ (fun p _ => hm p),?_⟩
  change (∫⁻ X, ∑ p ∈ E, N p X ∂wpProbability G g n) = _
  rw [lintegral_finsetSum _ (fun p _ => hm p),ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl (fun p _ => (hLaw p).2)
  · exact fun p _ => generalPlanarRemainderMomentTerm_nonneg T hg (by omega) p.2 (I p)

include Slices MI in
/-- The sum over all genuine rooted nonstar shapes partitions the original
    WP remainder exactly, with the same lengths and marking. -/
theorem native_cap_remainder_lintegral_eq (C : CollarGeometry G H T)
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (s t a b : Fin r → ℝ) (L : ℝ) (hL₀ : 0 ≤ L) (hL : L < 2*Real.arsinh 1)
    (hN : ∀ j : CapStarAllocation g n r a b, (∑ i, ((j i).val+2)) < n)
    (hbox : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    let hg₁ : 1 ≤ g := by omega
    let f (X : G.Moduli g n (fun _ => 0)) := ∑ q : RootedCutShape r,
      nativeCapRemainderShapeCount A hc T W₀ β hg₁ q s t a b L X
    Measurable f ∧ (∫⁻ X, f X ∂wpProbability G g n) =
      ENNReal.ofReal (remainderCapRectangleMoment H T g n r s t a b) := by
  intro hg₁ f
  have hShape (q : RootedCutShape r) :=
    native_cap_remainder_shape_lintegral_eq A hc T W₀ β Slices MI
      hg hn hLabels q s t a b L hL₀ hN hbox
  have hMeas (q : RootedCutShape r) := (hShape q).1
  refine ⟨Finset.measurable_sum _ (fun q _ => hMeas q),?_⟩
  change (∫⁻ X, ∑ q : RootedCutShape r, nativeCapRemainderShapeCount A hc T W₀ β hg₁ q s t a b L X
    ∂wpProbability G g n) = _
  rw [lintegral_finsetSum _ (fun q _ => hMeas q),
    remainderCapRectangleMoment_eq_shape_sum T C MI hg s t a b L hL₀ hL hN hbox,
    ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl (fun q _ => (hShape q).2)
  · exact fun q _ => Finset.sum_nonneg (fun p _ =>
      generalPlanarRemainderMomentTerm_nonneg T hg (by omega) p.2 _)

variable (ng : ℕ → ℕ)
  (labels : ∀ g (X : G.Moduli g (ng g) (fun _ => 0)), Fin (ng g) ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g (ng g) X).group)

include Slices MI in
/-- The original marked cut count for each fixed rooted nonstar shape
    has mean at most a constant times `η^(r-d)` in the compact mark window. -/
theorem original_native_cap_remainder_shape_mean_le
    (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hst : WP.Stable g (ng g)), SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g (ng g)) (labels g) hst)
    (r : ℕ) (q : RootedCutShape r) (s t a b : ℕ → Fin r → ℝ) (W M A₀ : ℝ)
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hA₀ : 0 < A₀)
    (hs : ∀ g i, 0 ≤ s g i) (hWT : ∀ g i, t g i ≤ W)
    (hMb : ∀ g i, b g i ≤ M) (hAa : ∀ g i, A₀ ≤ a g i) :
    let L (g : ℕ) := W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (hg : 1 ≤ g),
      let f := nativeCapRemainderShapeCount A hc T W₀ (labels g) hg q (s g) (t g) (a g) (b g) (L g)
      Measurable f ∧ (∫⁻ X, f X ∂wpProbability G g (ng g)) ≤
        ENNReal.ofReal (B * (denseEta g (ng g))^(r - shapeDegree q 0)) := by
  intro L
  obtain ⟨B,hB,hRate⟩ := cap_remainder_shape_moment_le_eta_power T ng hn hsub r q s t a b W M A₀
    hW hM hA₀ hs hWT hMb hAa
  have hwindow := dense_window_data ng hn ((r:ℝ)*(M+1))
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hwindow,hRate] with g hg₂ hwindow hRate
  obtain ⟨hg₁,hn₂,_,_,hK⟩ := hwindow
  intro hg f
  have hL₀ : 0 ≤ L g := by
    obtain ⟨_,he,_,_,hS⟩ := dense_parameters_positive P g (ng g) hg hn₂
    exact div_nonneg (mul_nonneg hW hM) (mul_nonneg he.le hS.le)
  have hN (j : CapStarAllocation g (ng g) r (a g) (b g)) : (∑ i, ((j i).val+2)) < ng g := by
    have h := hK (∑ i, ((j i).val+2)) (cap_mark_total_bound hg₁ hn₂ M (hMb g) j)
    omega
  have hbox := cap_compact_score_box_subset (P := P) hg hn₂ (s g) (t g)
    (a g) (b g) W M hW (hs g) (hWT g) (hMb g)
  obtain ⟨hm,hEq⟩ := native_cap_remainder_shape_lintegral_eq A hc T W₀ (labels g) Slices MI
    hg₂ hn₂ (hLabels g _) q (s g) (t g) (a g) (b g) (L g) hL₀ hN hbox
  exact ⟨hm,hEq.trans_le (ENNReal.ofReal_le_ofReal (hRate hg))⟩

include Slices MI in
/-- Uniform (O(eta)) for the full original WP nonstar remainder.
    The same exceptional initial segment and constant apply to every
    collection of compact marked rectangles in the prescribed bounds. -/
theorem original_native_cap_remainder_mean_uniform_le (C : CollarGeometry G H T)
    (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hst : WP.Stable g (ng g)), SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g (ng g)) (labels g) hst)
    (r : ℕ) (W M A₀ : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA₀ : 0 < A₀) :
    let L (g : ℕ) := W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (hg : 1 ≤ g) (s t a b : Fin r → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) → (∀ i, b i ≤ M) → (∀ i, A₀ ≤ a i) →
      let f (X : G.Moduli g (ng g) (fun _ => 0)) := ∑ q : RootedCutShape r,
        nativeCapRemainderShapeCount A hc T W₀ (labels g) hg q s t a b (L g) X
      Measurable f ∧
        (∫⁻ X, f X ∂wpProbability G g (ng g)) =
          ENNReal.ofReal (remainderCapRectangleMoment H T g (ng g) r s t a b) ∧
        (∫⁻ X, f X ∂wpProbability G g (ng g)) ≤ ENNReal.ofReal (B * denseEta g (ng g)) := by
  intro L
  obtain ⟨B,hB,hRate⟩ := remainderCapRectangleMoment_uniform_le_eta T C MI ng hn hsub
    r W M A₀ hW hM hA₀
  have hL := subcubic_physical_waist_zero P ng hn hsub W M
  have hcoll : 0 < 2*Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  have hwindow := dense_window_data ng hn ((r:ℝ)*(M+1))
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hwindow,hRate,hL.eventually_lt_const hcoll]
    with g hg₂ hwindow hRate hL
  obtain ⟨hg₁,hn₂,_,_,hK⟩ := hwindow
  intro hg s t a b hs hWT hMb hAa f
  have hL₀ : 0 ≤ L g := by
    obtain ⟨_,he,_,_,hS⟩ := dense_parameters_positive P g (ng g) hg hn₂
    exact div_nonneg (mul_nonneg hW hM) (mul_nonneg he.le hS.le)
  have hN (j : CapStarAllocation g (ng g) r a b) : (∑ i, ((j i).val+2)) < ng g := by
    have h := hK (∑ i, ((j i).val+2)) (cap_mark_total_bound hg₁ hn₂ M hMb j)
    omega
  have hbox := cap_compact_score_box_subset (P := P) hg hn₂ s t a b W M hW hs hWT hMb
  obtain ⟨hm,hEq⟩ := native_cap_remainder_lintegral_eq A hc T W₀ (labels g) Slices MI C
    hg₂ hn₂ (hLabels g _) s t a b (L g) hL₀ hL hN hbox
  exact ⟨hm,hEq,hEq.trans_le (ENNReal.ofReal_le_ofReal (hRate s t a b hs hWT hMb hAa))⟩

end WP.V5.DenseCapCount
