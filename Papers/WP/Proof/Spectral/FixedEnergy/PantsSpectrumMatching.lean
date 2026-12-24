import Papers.WP.Proof.Spectral.FixedEnergy.BufferedPantsLowerBound
import Papers.WP.Proof.Spectral.FixedEnergy.PantsSecondMoment
import Papers.WP.Proof.Critical.PantsTrimming.Count
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.RealMoment

/-! Quadratic pants concentration and first moment exhaustion give (V.4). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.PantsTrimming WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.NativeFullAssembly
open WP.V5.Critical.DisjointPants
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal Asymptotics _root_.Topology Classical

private theorem waist_mass_nonneg (d : ℝ) :
    0 ≤ ∫ s in Ioc 0 d, Real.sinh (s / 2) / (8 * Real.pi ^ 2) :=
  setIntegral_nonneg measurableSet_Ioc (fun s hs =>
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hs.1])) (by positivity))

private theorem exists_small_waist_mass (F : ActualFunnelFamily) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ (∫ s in Ioc 0 d, Real.sinh (s / 2) / (8 * Real.pi ^ 2)) < ε := by
  let f (d : ℝ) := edgeIntensityConstant * (2 * (Real.cosh (d / 2) - 1))
  have hf : Continuous f := by fun_prop
  have hf₀ : f 0 = 0 := by simp [f]
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff.mp (show ContinuousAt f (0:ℝ) from hf.continuousAt)) ε hε
  let d := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let d₀ : NNReal := ⟨d,hd.le⟩
  let t := energyHomeomorph d₀
  have h₁ := fixedEnergyLimitMeasure_prefix F t
  have h₂ := fixed_energy_prefix_mass_eq F t
  rw [h₁] at h₂
  have hSymm : (energyHomeomorph.symm t : ℝ) = d := by
    change ((energyHomeomorph.symm (energyHomeomorph d₀) : NNReal) : ℝ) = d
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [hSymm] at h₂
  rw [ENNReal.toReal_ofReal (waist_mass_nonneg d)] at h₂
  refine ⟨d,hd,?_⟩
  rw [h₂]
  change f d < ε
  have hdist : dist d 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hd]; dsimp [d]; linarith
  have hh := h hdist
  rw [hf₀,Real.dist_eq,sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

private theorem exists_buffered_prefix (F : ActualFunnelFamily) (t : ActualOperator.LowEnergy)
    (ht : 0 < t.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ActualOperator.LowEnergy, 0 < a.val ∧ a < t ∧
      (fixedEnergyLimitMeasure F (Iic t)).toReal -
        (fixedEnergyLimitMeasure F (Iic a)).toReal < ε := by
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff.mp
    (fixed_energy_prefix_mass_continuous F).continuousAt) ε hε
  let r := min (δ / 2) (t.val / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrt : r < t.val := (min_le_right _ _).trans_lt (by linarith)
  let a : ActualOperator.LowEnergy := ⟨t.val-r,by linarith,by linarith [t.property.2]⟩
  have hat : a < t := by change t.val-r < t.val; linarith
  have hdist : dist a t < δ := by
    change dist (t.val-r) t.val < δ
    rw [Real.dist_eq,show t.val-r-t.val = -r by ring,abs_neg,abs_of_pos hr]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hh := h hdist
  rw [Real.dist_eq] at hh
  refine ⟨a,by change 0 < t.val-r; linarith,hat,?_⟩
  exact (abs_lt.mp hh).1 |> (fun hh => by linarith)

private theorem normalized_nonnegative_expectation_zero {Ω : ℕ → Type u}
    [∀ g, MeasurableSpace (Ω g)] (p : ∀ g, Measure (Ω g)) (f : ∀ g, Ω g → ℝ≥0∞)
    (scale : ℕ → ℝ) (hf : ∀ᶠ g in atTop, Measurable (f g))
    (hpoint : ∀ g x, f g x ≠ ⊤)
    (hfinite : ∀ᶠ g in atTop, (∫⁻ X, f g X ∂p g) ≠ ⊤)
    (hrate : (fun g => (∫⁻ X, f g X ∂p g).toReal) =o[atTop] scale) :
    (∀ᶠ g in atTop, Integrable (fun X => (f g X).toReal / scale g) (p g)) ∧
    Tendsto (fun g => ∫ X, (f g X).toReal / scale g ∂p g) atTop (𝓝 0) := by
  constructor
  · filter_upwards [hf,hfinite] with g hg hfin
    exact (integrable_toReal_of_lintegral_ne_top hg.aemeasurable hfin).div_const _
  · refine hrate.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hf] with g hg
    rw [integral_div,integral_toReal hg.aemeasurable (ae_of_all _ (fun X => lt_top_iff_ne_top.mpr (hpoint g X)))]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
  (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
  (hGraph : SourceGraphCertificates W)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
  (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
  (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
  (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)

include MI hn hd hfast in
private theorem actual_fixed_pants_waist_real_mean (d : ℝ) (hd₀ : 0 ≤ d) :
    (∀ᶠ g in atTop, Integrable
      (fun X : G.Moduli g (n g) (fun _ => 0) => (H.pantsCount X d : ℝ) / ((n g : ℝ)^2/g))
      (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0), (H.pantsCount X d : ℝ) / ((n g : ℝ)^2/g)
      ∂wpProbability G g (n g)) atTop (𝓝 (∫ s in Ioc 0 d, Real.sinh (s / 2) / (8 * Real.pi ^ 2))) := by
  obtain ⟨ht,hi⟩ := real_normalized_pants_moment (H:=H) n hfast d 1 _ (waist_mass_nonneg d)
    (by simpa only [pow_one] using sublinear_pants_waist_mean T MI n hn hd d hd₀)
  simpa only [pow_one] using And.intro hi ht

include MI hn hd hfast in
private theorem actual_fixed_pants_energy_real_mean (F : ActualFunnelFamily) (t : ActualOperator.LowEnergy) :
    (∀ᶠ g in atTop, Integrable
      (fun X : G.Moduli g (n g) (fun _ => 0) => (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g))
      (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0), (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)
      ∂wpProbability G g (n g)) atTop (𝓝 ((fixedEnergyLimitMeasure F (Iic t)).toReal)) := by
  let d : ℝ := energyHomeomorph.symm t
  rw [fixedEnergyLimitMeasure_prefix,ENNReal.toReal_ofReal (waist_mass_nonneg d)]
  have he {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      (pantsEnergyCount H X t.val : ℝ) = (H.pantsCount X d : ℝ) := by
    exact_mod_cast ((pantsEnergyPointMeasure_count H X t).symm.trans (pantsEnergyPointMeasure_prefix H X t))
  simp_rw [he]
  exact actual_fixed_pants_waist_real_mean T MI n hn hd hfast d (energyHomeomorph.symm t).property

include D AC MI hn hd hfast in
theorem actual_fixed_energy_pants_spectrum_L1_of_buffered_count
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val)
    (hReduction : ∀ (a : ActualOperator.LowEnergy), 0 < a.val → a < t →
      ∀ d : ℝ, 0 < d → ∃ U : ℝ, 0 < U ∧
      ∃ C : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℝ≥0∞,
        (∀ g X, C g X ≠ ⊤) ∧
        (∀ᶠ g in atTop, Measurable (C g)) ∧
        (∀ᶠ g in atTop, (∫⁻ X, C g X ∂wpProbability G g (n g)) ≠ ⊤) ∧
        (fun g => (∫⁻ X, C g X ∂wpProbability G g (n g)).toReal) =o[atTop]
          (fun g => (n g : ℝ)^2/g) ∧
        (∀ᶠ g in atTop, ∀ X, (pantsEnergyCount H X a.val : ℝ) ≤
          actualPositiveEnergyPrefixCount W hGraph X t + (H.pantsCount X d : ℝ) +
          (Nat.card (IntersectingPantsPair T X U) : ℝ) + (C g X).toReal + 1)) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)| ∂wpProbability G g (n g))
      atTop (𝓝 0) := by
  let F₀ := SchulzeExact.positiveFamily F
  let scale (g : ℕ) : ℝ := (n g : ℝ)^2/g
  have hScale : Tendsto scale atTop atTop := by
    have hh := (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp hfast
    apply hh.congr'
    filter_upwards [] with g
    dsimp only [Function.comp_apply,scale]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  let Ω (g : ℕ) := G.Moduli g (n g) (fun _ => 0)
  let p (g : ℕ) := wpProbability G g (n g)
  let N (g : ℕ) (X : Ω g) := actualPositiveEnergyPrefixCount W hGraph X t / scale g
  let Z (e : ActualOperator.LowEnergy) (g : ℕ) (X : Ω g) := (pantsEnergyCount H X e.val : ℝ) / scale g
  let ν (e : ActualOperator.LowEnergy) := (fixedEnergyLimitMeasure F₀ (Iic e)).toReal
  obtain ⟨hIN,hN⟩ := actual_sublinear_expected_closed_prefix W hGraph D S RH F BG J PC h
    (fun g => g) n tendsto_id hn hd t ht
  obtain ⟨hIZ,hZ⟩ := actual_fixed_pants_energy_real_mean T MI n hn hd hfast F₀ t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha,hat,hNear⟩ := exists_buffered_prefix F₀ t ht (ε/8) (by positivity)
  obtain ⟨d,hd₀,hSmall⟩ := exists_small_waist_mass F₀ (ε/8) (by positivity)
  obtain ⟨U,hU,C,hPoint,hMColl,hFD,hLD,hLower'⟩ := hReduction a ha hat d hd₀
  let Small (g : ℕ) (X : Ω g) := (H.pantsCount X d : ℝ) / scale g
  let Cross (g : ℕ) (X : Ω g) := (Nat.card (IntersectingPantsPair T X U) : ℝ) / scale g
  let Coll (g : ℕ) (X : Ω g) :=
    (C g X).toReal / scale g
  let E (g : ℕ) (X : Ω g) := Small g X + Cross g X + Coll g X + (scale g)⁻¹
  let Emean (g : ℕ) := (∫ X, Small g X ∂p g) + (∫ X, Cross g X ∂p g) +
    (∫ X, Coll g X ∂p g) + (scale g)⁻¹
  obtain ⟨hIa,hZa⟩ := actual_fixed_pants_energy_real_mean T MI n hn hd hfast F₀ a
  obtain ⟨hISmall,hLsmall⟩ := actual_fixed_pants_waist_real_mean T MI n hn hd hfast d hd₀.le
  obtain ⟨hFC,hLC⟩ := sublinear_intersecting_pants_expected_count_isLittleO
    A.ambient T AC Cuts W D.slices BGCut (fun g => g) n tendsto_id hn hd b hLabels U hU.le
  have hMcross : ∀ᶠ g in atTop, Measurable
      (fun X : Ω g => (Nat.card (IntersectingPantsPair T X U) : ℝ≥0∞)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    exact (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp
      (intersecting_pants_pair_count_measurable A.ambient T AC MI hg (n:=n g) U)
  obtain ⟨hICross,hLCross⟩ := normalized_nonnegative_expectation_zero p
    (fun g X => (Nat.card (IntersectingPantsPair T X U) : ℝ≥0∞)) scale
    hMcross (fun _ _ => ENNReal.natCast_ne_top _) hFC hLC
  simp only [ENNReal.toReal_natCast] at hICross hLCross
  obtain ⟨hIColl,hLColl⟩ := normalized_nonnegative_expectation_zero p C scale
    hMColl hPoint hFD hLD
  have hInv := tendsto_inv_atTop_zero.comp hScale
  have hELim : Tendsto Emean atTop (𝓝 (∫ s in Ioc 0 d, Real.sinh (s / 2) / (8 * Real.pi ^ 2))) := by
    simpa only [Emean,Small,Cross,Coll,Function.comp_apply,add_zero] using
      (((hLsmall.add hLCross).add hLColl).add hInv)
  have hLim := (hN.sub hZ).add ((((hZ.sub hZa).add hELim).const_mul 2))
  have hVal : ν t - ν t + 2*(ν t - ν a +
      (∫ s in Ioc 0 d, Real.sinh (s / 2) / (8 * Real.pi ^ 2))) < ε := by
    change ν t - ν a < ε/8 at hNear
    linarith
  have hUpper := hLim.eventually_lt_const hVal
  filter_upwards [hIN,hIZ,hIa,hISmall,hICross,hIColl,
    hScale.eventually (eventually_gt_atTop 0), eventually_ge_atTop 2, hLower', hUpper]
    with g hiN hiZ hiA hiS hiC hiD hs hg₂ hLower hbound
  let _ := probability_all_cusps G g (n g) hg₂
  change Integrable (N g) (p g) at hiN
  change Integrable (Z t g) (p g) at hiZ
  change Integrable (Z a g) (p g) at hiA
  change Integrable (Small g) (p g) at hiS
  change Integrable (Cross g) (p g) at hiC
  change Integrable (Coll g) (p g) at hiD
  have herrorInt : Integrable (E g) (p g) := ((hiS.add hiC).add hiD).add (integrable_const _)
  have herrorMean : (∫ X, E g X ∂p g) = Emean g := by
    change (∫ X, ((Small g + Cross g) + Coll g) X + (fun _ : Ω g => (scale g)⁻¹) X ∂p g) = _
    rw [integral_add (f := (Small g + Cross g) + Coll g) (g := fun _ : Ω g => (scale g)⁻¹)
      ((hiS.add hiC).add hiD) (integrable_const _)]
    change (∫ X, (Small g + Cross g) X + Coll g X ∂p g) +
      (∫ _ : Ω g, (scale g)⁻¹ ∂p g) = _
    rw [integral_add (f := Small g + Cross g) (g := Coll g) (hiS.add hiC) hiD]
    change (∫ X, Small g X + Cross g X ∂p g) + (∫ X, Coll g X ∂p g) +
      (∫ _ : Ω g, (scale g)⁻¹ ∂p g) = _
    rw [integral_add hiS hiC, integral_const]
    simp only [Emean, Measure.real_def, p, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  have hmono (X : Ω g) : Z a g X ≤ Z t g X := by
    apply div_le_div_of_nonneg_right _ hs.le
    have hMonoCount : pantsEnergyCount H X a.val ≤ pantsEnergyCount H X t.val := by
      let U (r : ℝ) := {γ : H.Primitive g (n g) X // modelEnergy (H.length γ) ≤ r ∧
        ∃ V : Finset (Fin (n g)), H.planarSide γ = some V ∧ V.card = 2}
      let _ : Finite (U t.val) := pantsEnergyCount_finite H X t.val ht t.property.2
      let f (γ : U a.val) : U t.val := ⟨γ.val,γ.property.1.trans hat.le,γ.property.2⟩
      exact Nat.card_le_card_of_injective f (fun γ γ' he =>
        Subtype.ext (congrArg (fun x : U t.val => x.val) he))
    exact_mod_cast hMonoCount
  have hpoint (X : Ω g) : |N g X - Z t g X| ≤
      (N g X - Z t g X) + 2 * (Z t g X - Z a g X + E g X) := by
    have hh := hLower X
    have hs' : Z a g X ≤ N g X + E g X := by
      have hh' := div_le_div_of_nonneg_right hh hs.le
      dsimp only [N,Z,E,Small,Cross,Coll]
      simp only [add_div,one_div] at hh'
      linarith
    have he (X : Ω g) : 0 ≤ E g X := by
      dsimp only [E,Small,Cross,Coll]
      positivity
    exact abs_le.mpr ⟨by linarith,by linarith [hmono X,he X]⟩
  have hA := hiN.sub hiZ
  have hB := (hiZ.sub hiA).add herrorInt
  have hle : (∫ X, |N g X - Z t g X| ∂p g) ≤
      (∫ X, N g X ∂p g) - (∫ X, Z t g X ∂p g) +
        2 * ((∫ X, Z t g X ∂p g) - (∫ X, Z a g X ∂p g) + Emean g) := by
    calc
      _ ≤ ∫ X, (N g X - Z t g X) + 2 * (Z t g X - Z a g X + E g X) ∂p g :=
        integral_mono hA.abs (hA.add (hB.const_mul 2)) hpoint
      _ = _ := by
        change (∫ X, (N g - Z t g) X +
          (fun Y => 2 * (Z t g - Z a g + E g) Y) X ∂p g) = _
        rw [integral_add (f := N g - Z t g) (g := fun Y => 2 * (Z t g - Z a g + E g) Y)
          hA (hB.const_mul 2), integral_const_mul]
        change (∫ X, N g X - Z t g X ∂p g) +
          2 * (∫ X, (Z t g - Z a g) X + E g X ∂p g) = _
        rw [integral_sub hiN hiZ, integral_add (f := Z t g - Z a g) (g := E g)
          (hiZ.sub hiA) herrorInt]
        change _ + 2 * ((∫ X, Z t g X - Z a g X ∂p g) + (∫ X, E g X ∂p g)) = _
        rw [integral_sub hiZ hiA,herrorMean]
  change _ < ε at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact hle.trans_lt hbound

include D AC MI hn hd hfast in
/-- Equation (V.4) for the positive continuity thresholds in the physical
subquarter range, on the original WP law and closed-operator spectrum. -/
theorem actual_fixed_energy_pants_spectrum_L1
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)| ∂wpProbability G g (n g))
      atTop (𝓝 0) := by
  apply actual_fixed_energy_pants_spectrum_L1_of_buffered_count W D hGraph T AC MI n hn hd hfast
    Cuts S RH F BG J PC h BGCut b hLabels t ht
  intro a ha hat d hd₀
  let F₀ := SchulzeExact.positiveFamily F
  have stable03 : WP.Stable 0 3 := by decide
  obtain ⟨U,hU,hLower⟩ := actual_buffered_pants_prefix_le_spectrum W D.slices hGraph T AC Cuts
    F₀ stable03 R₀ P₀ pants₀ a t ha hat
  obtain ⟨L,hL,hLower'⟩ := hLower d hd₀
  obtain ⟨hFD,hLD⟩ := sublinear_pants_collision_deletion_majorant_isLittleO
    A.ambient T AC W D.slices (fun g => g) n tendsto_id hn hd b hLabels L hL
  refine ⟨U,hU,(fun g X => pantsCollisionDeletionMajorant A.ambient T AC X (b g) L),
    fun g X => pantsCollisionDeletionMajorant_ne_top A.ambient T AC X (b g) L,?_,hFD,hLD,?_⟩
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact pantsCollisionDeletionMajorant_measurable A.ambient T AC (b g) W D.slices hg hs (hLabels g hs) L
  · filter_upwards [eventually_ge_atTop (Nat.ceil (2*L/Real.pi)+3),hn.eventually_ge_atTop 1] with g hg hng
    exact fun X => hLower' g (n g) X hng hg (b g)

include D AC MI hn hd hfast in
theorem actual_fixed_energy_prefix_L1_of_matching
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val)
    (hV4 : Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)| ∂wpProbability G g (n g))
      atTop (𝓝 0)) :
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal|
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let F₀ := SchulzeExact.positiveFamily F
  let ν := (fixedEnergyLimitMeasure F₀ (Iic t)).toReal
  let N (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)
  let p (g : ℕ) := wpProbability G g (n g)
  have hV3 := sublinear_pants_energy_count_L2 A.ambient T AC Cuts MI W D.slices BGCut n b hLabels
    hn hd hfast F₀ t
  have hIN := (actual_sublinear_expected_closed_prefix W hGraph D S RH F BG J PC h
    (fun g => g) n tendsto_id hn hd t ht).1
  refine ⟨hIN,?_⟩
  have hI1 := (actual_fixed_pants_energy_real_mean T MI n hn hd hfast F₀ t).1
  let d : ℝ := energyHomeomorph.symm t
  have hd₀ : 0 ≤ d := (energyHomeomorph.symm t).property
  have h₂ := (real_normalized_pants_moment (H:=H) n hfast d 2 _ (sq_nonneg _)
    (sublinear_pants_waist_second_moment A.ambient T AC Cuts MI W D.slices BGCut
      n b hLabels hn hd hfast d hd₀)).2
  have he {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      (pantsEnergyCount H X t.val : ℝ) = (H.pantsCount X d : ℝ) := by
    exact_mod_cast ((pantsEnergyPointMeasure_count H X t).symm.trans (pantsEnergyPointMeasure_prefix H X t))
  have hI2 : ∀ᶠ g in atTop, Integrable (fun X => (Z g X) ^ 2) (p g) := by
    simpa only [Z,p,he] using h₂
  have hSqrt : Tendsto (fun g => Real.sqrt (∫ X, (Z g X - ν)^2 ∂p g)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hV3
    rw [Real.sqrt_zero] at hh
    exact hh.congr' (Eventually.of_forall (fun _ => rfl))
  have hL1 : Tendsto (fun g => ∫ X, |Z g X - ν| ∂p g) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ hSqrt
    filter_upwards [hI1,hI2,eventually_ge_atTop (2:ℕ)] with g hg₁ hg₂ hg
    let _ := probability_all_cusps G g (n g) hg
    change Integrable (Z g) (p g) at hg₁
    have hgSq : Integrable (fun X => (Z g X - ν)^2) (p g) := by
      apply ((hg₂.sub (hg₁.const_mul (2 * ν))).add (integrable_const (ν^2))).congr
      exact ae_of_all _ (fun X => by simp only [Pi.add_apply,Pi.sub_apply]; ring)
    exact (WP.V5.NonsimpleL2.integral_abs_le_sqrt_second
      (hg₁.sub (integrable_const ν)).aestronglyMeasurable hgSq).2
  have h := hV4.add hL1
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ h
  filter_upwards [hIN,hI1,eventually_ge_atTop (2:ℕ)] with g hgN hgZ hg
  let _ := probability_all_cusps G g (n g) hg
  change Integrable (N g) (p g) at hgN
  change Integrable (Z g) (p g) at hgZ
  have hi₁ := (hgN.sub hgZ).abs
  have hi₂ := (hgZ.sub (integrable_const ν)).abs
  change Integrable (fun X => |N g X - Z g X|) (p g) at hi₁
  change Integrable (fun X => |Z g X - ν|) (p g) at hi₂
  change (∫ X, |N g X - ν| ∂p g) ≤ (∫ X, |N g X - Z g X| ∂p g) + (∫ X, |Z g X - ν| ∂p g)
  rw [←integral_add hi₁ hi₂]
  exact integral_mono (hgN.sub (integrable_const ν)).abs (hi₁.add hi₂) (fun X => by
    change |N g X - ν| ≤ |N g X - Z g X| + |Z g X - ν|
    rw [show N g X - ν = (N g X - Z g X) + (Z g X - ν) by ring]
    exact abs_add_le _ _)

include D AC MI hn hd hfast in
/-- The actual normalized positive eigenvalue prefix converges in mean to
the original funnel intensity. This is the prefix form of Theorem 19.1. -/
theorem actual_fixed_energy_prefix_L1
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val) :
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal|
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  exact actual_fixed_energy_prefix_L1_of_matching W D hGraph T AC MI n hn hd hfast
    Cuts S RH F BG J PC h BGCut b hLabels t ht
    (actual_fixed_energy_pants_spectrum_L1 W D hGraph T AC MI n hn hd hfast Cuts S RH
      F BG J PC h BGCut R₀ P₀ pants₀ b hLabels t ht)

/-- The actual spectral count at zero is zero, since the original positive
measure removed the constant mode. -/
theorem actual_fixed_energy_zero_prefix_count {g m : ℕ}
    (X : G.Moduli g m (fun _ => 0)) (t : ActualOperator.LowEnergy) (ht : t.val = 0) :
    actualPositiveEnergyPrefixCount W hGraph X t = 0 := by
  by_cases hs : WP.Stable g m
  · rw [actualPositiveEnergyPrefixCount, dite_eq_left hs]
    change (ActualOperator.lowEnergyMeasure (sourceLift W g m hs X).group (hGraph g m hs X)
      {e | e.val ≤ t.val}).toReal = 0
    rw [actualLowMeasure_window_eq_finrank, ht]
    let Q := sourceLift W g m hs X
    let hQ := hGraph g m hs X
    let empty : IsEmpty {e : ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ (0:ℝ)} :=
      ⟨fun e => (not_le_of_gt e.property.1) e.property.2⟩
    have hWin : actualWindowSpace Q.group hQ 0 = ⊥ :=
      @iSup_of_empty _ _ _ empty
        (fun e => PartialSpectral.eigenspace (ActualOperator.laplacian Q.group hQ) e.val.val)
    rw [hWin]
    simp
  · simp [actualPositiveEnergyPrefixCount,hs]

/-- The funnel intensity has no zero-energy atom. -/
theorem fixed_energy_zero_prefix_mass (F : ActualFunnelFamily) (t : ActualOperator.LowEnergy)
    (ht : t.val = 0) : fixedEnergyLimitMeasure F (Iic t) = 0 := by
  have h : t = energyHomeomorph 0 := Subtype.ext (ht.trans energyHomeomorph_zero.symm)
  have hzero : energyHomeomorph.symm t = 0 := by
    rw [h,Homeomorph.symm_apply_apply]
  rw [fixedEnergyLimitMeasure_prefix,hzero]
  simp

/-- The positive physical model has no zero-energy waist count. -/
theorem actual_fixed_energy_zero_pants_count {g m : ℕ}
    (X : G.Moduli g m (fun _ => 0)) (t : ActualOperator.LowEnergy) (ht : t.val = 0) :
    pantsEnergyCount H X t.val = 0 := by
  have h : t = energyHomeomorph 0 := Subtype.ext (ht.trans energyHomeomorph_zero.symm)
  have hzero : energyHomeomorph.symm t = 0 := by rw [h,Homeomorph.symm_apply_apply]
  have hh := (pantsEnergyPointMeasure_count H X t).symm.trans (pantsEnergyPointMeasure_prefix H X t)
  rw [hzero] at hh
  have hh' : pantsEnergyCount H X t.val = H.pantsCount X 0 := by exact_mod_cast hh
  rw [hh',pantsCount_zero]

include D AC MI hn hd hfast in
/-- Equation (V.4) at every subquarter threshold, including zero. -/
theorem actual_fixed_energy_pants_spectrum_L1_all
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (t : ActualOperator.LowEnergy) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)| ∂wpProbability G g (n g))
      atTop (𝓝 0) := by
  by_cases ht : 0 < t.val
  · exact actual_fixed_energy_pants_spectrum_L1 W D hGraph T AC MI n hn hd hfast Cuts S RH
      F BG J PC h BGCut R₀ P₀ pants₀ b hLabels t ht
  have ht₀ : t.val = 0 := le_antisymm (le_of_not_gt ht) t.property.1
  simp only [actual_fixed_energy_zero_prefix_count W hGraph _ t ht₀,
    actual_fixed_energy_zero_pants_count _ t ht₀, Nat.cast_zero, zero_div, sub_zero, abs_zero, integral_zero]
  exact tendsto_const_nhds

include D AC MI hn hd hfast in
/-- The actual normalized prefix L¹ convergence includes the endpoint
(t=0), with no requirement of a positive threshold. -/
theorem actual_fixed_energy_prefix_L1_all
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (t : ActualOperator.LowEnergy) :
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal|
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  by_cases ht : 0 < t.val
  · exact actual_fixed_energy_prefix_L1 W D hGraph T AC MI n hn hd hfast Cuts S RH F BG
      J PC h BGCut R₀ P₀ pants₀ b hLabels t ht
  have ht₀ : t.val = 0 := le_antisymm (le_of_not_gt ht) t.property.1
  have hn₀ {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      actualPositiveEnergyPrefixCount W hGraph X t = 0 :=
    actual_fixed_energy_zero_prefix_count W hGraph X t ht₀
  simp only [hn₀,zero_div,fixed_energy_zero_prefix_mass (SchulzeExact.positiveFamily F) t ht₀,
    ENNReal.toReal_zero,sub_zero,abs_zero,integral_zero]
  exact ⟨Eventually.of_forall (fun _ => integrable_zero _ _ _),tendsto_const_nhds⟩

end WP.V5.Stage1.FixedEnergy
