import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tight deterministic WP means of the actual weighted positive and
negative Jordan parts. The closed-edge (V.13) estimates give Prokhorov's
hypotheses on the same nonnegative energy axis. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.Geometry.HyperbolicModel
open scoped _root_.Topology NNReal ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph)

def jordanSide (s : SignedMeasure ℝ≥0) (pos : Bool) : Measure ℝ≥0 :=
  if pos then s.toJordanDecomposition.posPart else s.toJordanDecomposition.negPart

private theorem jordanSide_le_variation (s : SignedMeasure ℝ≥0) (pos : Bool) :
    jordanSide s pos ≤ s.totalVariation := by
  cases pos <;> simp only [jordanSide,Bool.false_eq_true,ite_false,ite_true,SignedMeasure.totalVariation]
  · apply Measure.le_iff.2
    intro U hU
    rw [Measure.add_apply]
    exact le_add_of_nonneg_left bot_le
  · apply Measure.le_iff.2
    intro U hU
    rw [Measure.add_apply]
    exact le_add_of_nonneg_right bot_le

private def sourceWeightedJordanPart {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (pos : Bool) : Measure ℝ≥0 :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let μ := weightedMeasure (actualPositiveEnergyMeasure l.group C e (hGraph g n hs X)) t
    let ν := weightedMeasure (actualNegativeEnergyMeasure l.group C e) t
    if pos then μ - ν else ν - μ
  else 0

/-- Deterministic WP mean of one actual normalized weighted Jordan part. -/
def wpMeanWeightedJordan (_hE : SourceEisensteinIdentification W hGraph E)
    (g n : ℕ) (t : ℝ) (_ht : 0 < t) (pos : Bool) : Measure ℝ≥0 :=
  (wpProbability G g n).bind (fun X =>
    ((n:ℝ≥0∞)⁻¹) • sourceWeightedJordanPart W hGraph E X t pos)

variable (hE : SourceEisensteinIdentification W hGraph E)

private theorem sourceWeightedJordanPart_eq {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) (pos : Bool) :
    sourceWeightedJordanPart W hGraph E X t pos =
      jordanSide (actualWpWeightedSigned W hGraph E hE X t ht) pos := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    let hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let pair := actualNNRealPair l.group C e hg he hf
    have hi := actualNNReal_heat_integrable l.group C e hg he hf (t : ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) pair.1.toMeasure := by
      simpa only [real_heat_norm] using hi.1.norm
    have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) pair.2.toMeasure := by
      simpa only [real_heat_norm] using hi.2.norm
    let μ := weightedMeasure pair.1.toMeasure t
    let ν := weightedMeasure pair.2.toMeasure t
    let _ : IsFiniteMeasure μ := weightedMeasure_finite _ _ hp
    let _ : IsFiniteMeasure ν := weightedMeasure_finite _ _ hn
    rw [sourceWeightedJordanPart, dite_eq_left hs, actualWpWeightedSigned, dite_eq_left hs]
    change (if pos then μ - ν else ν - μ) = jordanSide (μ.toSignedMeasure - ν.toSignedMeasure) pos
    simp only [jordanSide, Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  · cases pos <;> simp [sourceWeightedJordanPart, actualWpWeightedSigned, hs, jordanSide,
      SignedMeasure.toJordanDecomposition_zero]

theorem wpMeanWeightedJordan_eq_signed
    (g n : ℕ) (t : ℝ) (ht : 0 < t) (pos : Bool) :
    wpMeanWeightedJordan W hGraph E hE g n t ht pos =
      (wpProbability G g n).bind (fun X =>
        ((n:ℝ≥0∞)⁻¹) • jordanSide (actualWpWeightedSigned W hGraph E hE X t ht) pos) := by
  unfold wpMeanWeightedJordan
  simp_rw [sourceWeightedJordanPart_eq W hGraph E hE _ t ht pos]

theorem source_normalized_jordan_measurable
    (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
    (g n : ℕ) (t : ℝ) (ht : 0<t) (pos : Bool) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ((n:ℝ≥0∞)⁻¹) • jordanSide (actualWpWeightedSigned W hGraph E hE X t ht) pos) := by
  have hJ := WP.Probability.measurable_signed_jordan_parts
    (fun X : G.Moduli g n (fun _ => 0) => actualWpWeightedSigned W hGraph E hE X t ht)
    (actual_wp_weighted_signed_eval_measurable W hGraph E hE T AC t ht)
  have hj : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      jordanSide (actualWpWeightedSigned W hGraph E hE X t ht) pos) := by
    cases pos
    · simpa only [jordanSide,Bool.false_eq_true,ite_false] using hJ.2
    · simpa only [jordanSide,ite_true] using hJ.1
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.smul_apply,smul_eq_mul]
  exact measurable_const.mul ((Measure.measurable_coe hB).comp hj)

private theorem source_normalized_variation_eq_ofReal {g n : ℕ} (hn : 0<n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : 0<t) (B : ℝ≥0) :
    (n:ℝ≥0∞)⁻¹ * (actualWpWeightedSigned W hGraph E hE X t ht).totalVariation (Ici B) =
      ENNReal.ofReal (actualWpVariationHeatTail W hGraph E hE X t B) := by
  let q := (actualWpWeightedSigned W hGraph E hE X t ht).totalVariation
  let z := (n:ℝ≥0∞)⁻¹ * q (Ici B)
  have hnf : (n:ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [hn.ne']
  have hz : z ≠ ⊤ := ENNReal.mul_ne_top hnf (measure_ne_top _ _)
  change z = _
  rw [←ENNReal.ofReal_toReal hz]
  congr 1
  unfold z
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  change (n:ℝ)⁻¹ * q.real (Ici B) = _
  rw [show q = _ from actual_wp_weighted_signed_totalVariation W hGraph E hE X t ht,
    weightedMeasure_real_set _ _ (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X t ht).1 _ measurableSet_Ici]
  unfold actualWpVariationHeatTail
  ring

/-- Quantitative uniform tightness of both deterministic expected Jordan
parts at each fixed positive heat time, with the (V.13) decay. -/
theorem actual_wp_mean_weighted_jordan_tail
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ i in atTop, ∀ pos : Bool, ∀ B : ℝ≥0,
      wpMeanWeightedJordan W hGraph E hE (gs i) (ns i) t ht pos (Ici B) ≤
        ENNReal.ofReal (C*Real.exp (-t*(B:ℝ)/2)) := by
  obtain ⟨C,hC,hL⟩ := actual_wp_expected_intrinsic_variation_tail W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  refine ⟨C,hC,?_⟩
  filter_upwards [hL,hn.eventually_ge_atTop 3] with i hi hni pos B
  obtain ⟨hI,hB⟩ := hi B
  rw [wpMeanWeightedJordan_eq_signed, Measure.bind_apply measurableSet_Ici
    (source_normalized_jordan_measurable W hGraph E hE T AC _ _ t ht pos).aemeasurable]
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal (actualWpVariationHeatTail W hGraph E hE X t B)
        ∂wpProbability G (gs i) (ns i) := by
      apply lintegral_mono
      intro X
      simp only [Measure.smul_apply,smul_eq_mul]
      rw [←source_normalized_variation_eq_ofReal W hGraph E hE (by omega) X t ht B]
      exact mul_le_mul' le_rfl (jordanSide_le_variation _ pos _)
    _ = ENNReal.ofReal (∫ X, actualWpVariationHeatTail W hGraph E hE X t B
        ∂wpProbability G (gs i) (ns i)) := by
      exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun X =>
        (actual_wp_intrinsic_variation_tail_pointwise W hGraph E hE X t ht B).1))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hB

/-- A common refining filter gives a weak limit of the two actual
normalized weighted WP Jordan means on the nonnegative energy axis. -/
theorem actual_wp_mean_weighted_jordan_joint_limit
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    ∃ (N₀ : ℕ) (l : Ultrafilter ℕ) (m : Bool → ℕ → FiniteMeasure ℝ≥0) (ν : Bool → FiniteMeasure ℝ≥0),
      (l : Filter ℕ) ≤ atTop ∧ (∀ pos k, (m pos k).toMeasure =
        wpMeanWeightedJordan W hGraph E hE (gs (N₀+k)) (ns (N₀+k)) t ht pos) ∧
      ∀ pos, Tendsto (m pos) (l : Filter ℕ) (𝓝 (ν pos)) := by
  obtain ⟨C,hC,hEv⟩ := actual_wp_mean_weighted_jordan_tail W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hEv
  let mass' : ℝ≥0 := ⟨C,hC.le⟩
  let b (k : ℕ) : ℝ≥0 := ⟨C*Real.exp (-t*(k:ℝ)/2), by positivity⟩
  have hb : Tendsto b atTop (𝓝 0) := by
    rw [←NNReal.tendsto_coe]
    change Tendsto (fun k : ℕ => C*Real.exp (-t*(k:ℝ)/2)) atTop (𝓝 0)
    have hneg : Tendsto (fun z : ℝ => -(t/2)*z^1) atTop atBot :=
      tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_neg_of_pos (half_pos ht))
    have htend := (Real.tendsto_exp_atBot.comp (hneg.comp tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at htend
    convert htend using 1
    funext k
    simp only [Function.comp_apply,pow_one]
    ring_nf
  let K (k : ℕ) := Iic (k:ℝ≥0)
  have hK (k : ℕ) : IsCompact (K k) := by
    have he : K k = Icc (0:ℝ≥0) (k:ℝ≥0) := by ext x; simp [K]
    rw [he]
    exact isCompact_Icc
  have hKM : Monotone K := fun u v huv => Iic_subset_Iic.mpr (Nat.cast_le.mpr huv)
  let T₀ : Set (FiniteMeasure ℝ≥0) := {μ | μ.mass ≤ mass' ∧ ∀ k, μ (K k)ᶜ ≤ b k}
  have hT : IsCompact T₀ :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le mass' hb hK (Or.inr hKM)
  let Q (pos : Bool) (j : ℕ) := wpMeanWeightedJordan W hGraph E hE (gs (N₀+j)) (ns (N₀+j)) t ht pos
  have hmass (pos : Bool) (j : ℕ) : Q pos j univ ≤ ENNReal.ofReal C := by
    have hh := hN (N₀+j) (Nat.le_add_right _ _) pos 0
    have he : Ici (0:ℝ≥0) = univ := by ext x; simp
    simpa only [Q,he,NNReal.coe_zero,mul_zero,zero_div,Real.exp_zero,mul_one] using hh
  let R (pos : Bool) (j : ℕ) : FiniteMeasure ℝ≥0 :=
    ⟨Q pos j,⟨(hmass pos j).trans_lt ENNReal.ofReal_lt_top⟩⟩
  have hR (pos : Bool) (j : ℕ) : R pos j ∈ T₀ := by
    constructor
    · change (Q pos j univ).toNNReal ≤ mass'
      rw [←NNReal.coe_le_coe]
      change (Q pos j univ).toReal ≤ C
      simpa only [ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass pos j)
    · intro k
      have hsmall := measure_mono (μ:=Q pos j) (show (K k)ᶜ ⊆ Ici (k:ℝ≥0) from by
        intro x hx
        exact (lt_of_not_ge (show ¬ x ≤ (k:ℝ≥0) from hx)).le)
      have hh := (hsmall.trans (hN (N₀+j) (Nat.le_add_right _ _) pos (k:ℝ≥0)))
      change (Q pos j (K k)ᶜ).toNNReal ≤ b k
      rw [←NNReal.coe_le_coe]
      change (Q pos j (K k)ᶜ).toReal ≤ C*Real.exp (-t*(k:ℝ)/2)
      simpa only [NNReal.coe_natCast,ENNReal.toReal_ofReal (by positivity :
        0 ≤ C*Real.exp (-t*(k:ℝ)/2))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let q (j : ℕ) := (R true j,R false j)
  have hQ : (l.map q : Filter (FiniteMeasure ℝ≥0 × FiniteMeasure ℝ≥0)) ≤ 𝓟 (T₀ ×ˢ T₀) := by
    rw [Ultrafilter.coe_map]
    exact tendsto_principal.mpr (Eventually.of_forall (fun j => ⟨hR true j,hR false j⟩))
  obtain ⟨v,hv,hl⟩ := (hT.prod hT).ultrafilter_le_nhds (l.map q) hQ
  have hlim : Tendsto q (l:Filter ℕ) (𝓝 v) := by
    change Filter.map q (l:Filter ℕ) ≤ 𝓝 v
    simpa only [Ultrafilter.coe_map] using hl
  refine ⟨N₀,l,R,fun pos => if pos then v.1 else v.2,Ultrafilter.of_le _,fun _ _ => rfl,?_⟩
  intro pos
  cases pos
  · exact continuous_snd.continuousAt.tendsto.comp hlim
  · exact continuous_fst.continuousAt.tendsto.comp hlim

end WP.V5.Stage1.RegularizedHeat
