import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Papers.WP.Proof.Spectral.Hecke.Profile.EdgeProfileBasics
import Papers.WP.Proof.Spectral.Funnel.Energy.ModelEnergyRange
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingModelTails

/-! The exact moment inequality used in (K.27), retaining closed threshold
events and the ordered pair coefficient one half. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory
open scoped ENNReal NNReal

private theorem bounded_moment_tail_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D) (q b M : ℝ) (hq : 0<q)
    (hb : 0<b) (hBM : b<M) (hD₀ : ∀ x, 0≤D x) (hDM : ∀ x,D x≤M) :
    IntegrableOn (fun t => (q*t^(q-1))*(μ.real {x | t≤D x})) (Ioo b M) ∧
    (∫ t in Ioo b M, (q*t^(q-1))*(μ.real {x | t≤D x})) ≤ ∫ x, (D x)^q ∂μ := by
  let g (t : ℝ) := q*t^(q-1)
  let A (t : ℝ) := μ.real {x | t≤D x}
  let Q (x : Ω) := (D x)^q
  let I := Ioo b M
  have hM : 0<M := hb.trans hBM
  have hq₁ : -1<q-1 := by linarith
  have hg (s : ℝ) (_ : 0<s) : IntervalIntegrable g volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=s) hq₁).const_mul q
  have hg₀ (t : ℝ) (ht : 0≤t) : 0≤g t := mul_nonneg hq.le (Real.rpow_nonneg ht _)
  have hQ₀ (x : Ω) : 0≤Q x := Real.rpow_nonneg (hD₀ x) _
  have hQ : Integrable Q μ := by
    apply (integrable_const (M^q)).mono' (hD.pow_const q).aestronglyMeasurable
    filter_upwards with x
    change ‖Q x‖ ≤ M^q
    rw [Real.norm_eq_abs,abs_of_nonneg (hQ₀ x)]
    exact Real.rpow_le_rpow (hD₀ x) (hDM x) hq.le
  have hA₀ (t : ℝ) : 0≤A t := measureReal_nonneg
  have hA₁ (t : ℝ) : A t≤1 := measureReal_le_one
  have hA : Measurable A := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun x hx => hab.trans hx)
  have hgI : IntegrableOn g I := (hg M hM).1.mono_set
    (fun t ht => ⟨hb.trans ht.1,ht.2.le⟩)
  have hGI : IntegrableOn (fun t => g t*A t) I := by
    have hgM : Measurable g := measurable_const.mul (measurable_id.pow_const _)
    apply hgI.mono' ((hgM.mul hA).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (show MeasurableSet I from measurableSet_Ioo)] with t ht
    have hgt := hg₀ t (hb.trans ht.1).le
    change ‖g t*A t‖ ≤ g t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hgt (hA₀ t))]
    exact mul_le_of_le_one_right hgt (hA₁ t)
  have hInt (x : Ω) : (∫ t in (0:ℝ)..D x, g t)=Q x := by
    rw [show g=(fun t => q*t^(q-1)) from rfl,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hq₁),sub_add_cancel,Real.zero_rpow hq.ne',sub_zero]
    unfold Q
    field_simp [hq.ne']
  have hLayer := lintegral_comp_eq_lintegral_meas_le_mul μ (Eventually.of_forall hD₀) hD.aemeasurable hg
    ((ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi).mono (fun t ht => hg₀ t ht.le))
  simp_rw [hInt] at hLayer
  have hLeft₀ : 0≤∫ t in I, g t*A t := setIntegral_nonneg measurableSet_Ioo
    (fun t ht => mul_nonneg (hg₀ t (hb.trans ht.1).le) (hA₀ t))
  have hRight₀ : 0≤∫ x, Q x ∂μ := integral_nonneg hQ₀
  have hT (t : ℝ) (ht : t∈I) :
      ENNReal.ofReal (g t*A t) = μ {x | t≤D x} * ENNReal.ofReal (g t) := by
    rw [ENNReal.ofReal_mul (hg₀ t (hb.trans ht.1).le)]
    rw [show A t = (μ {x | t≤D x}).toReal from rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  have hLin : ENNReal.ofReal (∫ t in I, g t*A t) ≤ ENNReal.ofReal (∫ x, Q x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGI,
      ofReal_integral_eq_lintegral_ofReal hQ (Eventually.of_forall hQ₀),hLayer]
    · rw [setLIntegral_congr_fun measurableSet_Ioo hT]
      exact lintegral_mono_set (fun t ht => hb.trans ht.1)
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (show MeasurableSet I from measurableSet_Ioo)]
        with t ht
      exact mul_nonneg (hg₀ t (hb.trans ht.1).le) (hA₀ t)
  refine ⟨hGI,?_⟩
  simpa only [ENNReal.toReal_ofReal hLeft₀,ENNReal.toReal_ofReal hRight₀] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hLin

private theorem ordered_pair_bonferroni (z : ℕ) :
    (z:ℝ)-(z.descFactorial 2:ℝ)/2 ≤ if 0<z then 1 else 0 := by
  cases z with
  | zero => simp [Nat.descFactorial]
  | succ z =>
    rw [ite_eq_left (Nat.succ_pos _),show (2:ℕ)=1+1 by decide,Nat.descFactorial_succ,
      Nat.descFactorial_one,Nat.succ_sub_one,Nat.cast_mul,Nat.cast_succ]
    by_cases hz : z=0
    · simp [hz]
    · have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith [mul_nonneg (sub_nonneg.mpr hz') (Nat.cast_nonneg (α:=ℝ) z)]

/-- Actual expected counts and expected ordered pair counts give the
Bonferroni lower bound on the corresponding true closed deficit event. -/
theorem closed_tail_ge_first_minus_pair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (hD : Measurable D)
    (Z : Ω → ℕ) (t : ℝ)
    (hWitness : ∀ x, 0<Z x → t≤D x)
    (hFirst : Integrable (fun x => (Z x:ℝ)) μ)
    (hPair : Integrable (fun x => ((Z x).descFactorial 2:ℝ)) μ) :
    (∫ x, (Z x:ℝ) ∂μ)-(∫ x, ((Z x).descFactorial 2:ℝ) ∂μ)/2 ≤
      μ.real {x | t≤D x} := by
  let A := {x | t≤D x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hD
  have hI : Integrable (A.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hA
  have hDiff : Integrable (fun x => (Z x:ℝ)-((Z x).descFactorial 2:ℝ)/2) μ :=
    hFirst.sub (hPair.div_const 2)
  have hBound (x : Ω) : (Z x:ℝ)-((Z x).descFactorial 2:ℝ)/2 ≤ A.indicator (fun _ => (1:ℝ)) x := by
    have h := ordered_pair_bonferroni (Z x)
    by_cases hX : 0<Z x
    · rw [ite_eq_left hX] at h
      rw [indicator_of_mem (show x∈A from hWitness x hX)]
      exact h
    · rw [ite_eq_right hX] at h
      exact h.trans (indicator_nonneg (fun _ _ => zero_le_one) x)
  have h := integral_mono hDiff hI hBound
  rw [integral_sub hFirst (hPair.div_const 2),integral_div,
    integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one] at h
  exact h


open WP WP.External WP.V5.Task2.CriticalMoving WP.V5.Local WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.SharpFirstMoment WP.V5.Task2.CriticalMoving.Next

universe u v w

/-- The largest physical model deficit amongst the retained actual cuffs,
with value zero on an empty catalogue. -/
def retainedPantsPhysicalDeficit {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ} {X : G.Moduli g n (fun _=>0)}
    (C : Finset (H.Primitive g n X)) : ℝ :=
  (C.sup (fun γ => Real.toNNReal (1/4-modelEnergy (H.length γ))) : ℝ≥0)

/-- The literal inclusive threshold count of one retained original catalogue. -/
def retainedPantsPhysicalCount {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ} {X : G.Moduli g n (fun _=>0)}
    (C : Finset (H.Primitive g n X)) (t : ℝ) : ℕ := by
  classical
  exact (C.filter (fun γ => t ≤ 1/4-modelEnergy (H.length γ))).card

private theorem edge_tail_length_integrable_weighted (p b : ℝ) (hb : 0<b) (hB : b<1/4) :
    IntegrableOn (fun t => (p*t^(p-1))*edgeProfileTailLength t) (Ioo b (1/4)) := by
  let I := Ioo b (1/4:ℝ)
  let g (t : ℝ) := p*t^(p-1)
  let E (t : ℝ) := edgeProfileTailLength t
  have hM (s t : ℝ) (hst : s≤t) : edgeProfileTailMeasure t ≤ edgeProfileTailMeasure s := by
    unfold edgeProfileTailMeasure
    exact measure_mono (fun y hy => ⟨hy.1,hst.trans hy.2⟩)
  have hAnti : AntitoneOn E (Ici b) := by
    intro a ha d _ had
    exact ENNReal.toReal_mono (edgeProfileTailMeasure_finite a (hb.trans_le ha)).ne
      (hM a d had)
  have hEm : Measurable (fun t : ℝ => E (max t b)) :=
    (show Antitone (fun t : ℝ => E (max t b)) from
      fun a d had => hAnti (show max a b ∈ Ici b from mem_Ici.mpr (le_max_right _ _))
        (show max d b ∈ Ici b from mem_Ici.mpr (le_max_right _ _)) (max_le_max_right _ had)).measurable
  have hgm : Measurable g := measurable_const.mul (measurable_id.pow_const _)
  have hZero : (0:ℝ) ∉ uIcc b (1/4) := by
    rw [uIcc_of_le hB.le]
    exact fun h => hb.not_ge h.1
  have hgI : IntegrableOn g I := ((intervalIntegral.intervalIntegrable_rpow (r:=p-1)
      (a:=b) (b:=1/4) (Or.inr hZero)).const_mul p).1.mono_set Ioo_subset_Ioc_self
  have hEae : (fun t => g t*E (max t b)) =ᵐ[volume.restrict I] fun t => g t*E t := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (show MeasurableSet I from measurableSet_Ioo)]
      with t ht
    rw [max_eq_left ht.1.le]
  apply (hgI.norm.const_mul (E b)).mono' ((hgm.mul hEm).aestronglyMeasurable.congr hEae)
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (show MeasurableSet I from measurableSet_Ioo)] with t ht
  change ‖g t*E t‖ ≤ E b*‖g t‖
  have hE₀ : 0≤E t := ENNReal.toReal_nonneg
  have hE : E t≤E b := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.1.le) ht.1.le
  rw [norm_mul,Real.norm_of_nonneg hE₀,mul_comm (E b)]
  exact mul_le_mul_of_nonneg_left hE (norm_nonneg _)

/-- The original (K.27) lower moment on the physical WP surface and the
very same measurable retained catalogue at every threshold. The two
explicit inputs are the paper's uniform retained first and ordered pair
expectation estimates, with the original powers and normalization. -/
theorem wp_retained_pants_moment_lower_K27
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}
    (hs : WP.Stable g n) (hn : 0<n)
    (C : (X : G.Moduli g n (fun _=>0)) → Finset (H.Primitive g n X))
    (hMeas : Measurable (fun X => retainedPantsPhysicalDeficit H (C X)))
    (p b c alpha L Cpair : ℝ) (hp : 0<p) (hb : 0<b) (hB : b<1/4)
    (hFirstI : ∀ t∈Ioo b (1/4:ℝ), Integrable
      (fun X => (retainedPantsPhysicalCount H (C X) t:ℝ)) (wpProbability G g n))
    (hPairI : ∀ t∈Ioo b (1/4:ℝ), Integrable
      (fun X => ((retainedPantsPhysicalCount H (C X) t).descFactorial 2:ℝ)) (wpProbability G g n))
    (hFirst : ∀ t∈Ioo b (1/4:ℝ),
      (1-L)*alpha*edgeIntensityConstant*edgeProfileTailLength t ≤
        ∫ X, (retainedPantsPhysicalCount H (C X) t:ℝ) ∂wpProbability G g n)
    (hPairs : ∀ t∈Ioo b (1/4:ℝ),
      (∫ X, ((retainedPantsPhysicalCount H (C X) t).descFactorial 2:ℝ) ∂wpProbability G g n) ≤
        Cpair*c^4/t^2) :
    (1-L)*alpha*edgeIntensityConstant *
      (∫ t in Ioo b (1/4:ℝ), p*t^(p-1)*edgeProfileTailLength t) -
      ((p*Cpair)/2)*c^4*(∫ t in Ioo b (1/4:ℝ), t^(p-3)) ≤
        ∫ X, (retainedPantsPhysicalDeficit H (C X))^p ∂wpProbability G g n := by
  classical
  let Ω := G.Moduli g n (fun _=>0)
  let μ := wpProbability G g n
  let D (X : Ω) := retainedPantsPhysicalDeficit H (C X)
  let Z (t : ℝ) (X : Ω) := retainedPantsPhysicalCount H (C X) t
  let δ := (1-L)*alpha*edgeIntensityConstant
  let β := ((p*Cpair)/2)*c^4
  let _ : IsProbabilityMeasure μ := positive_cusps_probability G g n hs (by omega)
  have hDn (X : Ω) : 0≤D X := NNReal.coe_nonneg _
  have hDb (X : Ω) : D X≤1/4 := by
    let q : ℝ≥0 := ⟨1/4,by norm_num⟩
    let m : ℝ≥0 := (C X).sup (fun γ => Real.toNNReal (1/4-modelEnergy (H.length γ)))
    change (m:ℝ) ≤ (q:ℝ)
    have hm : m≤q := Finset.sup_le fun γ _ => Real.toNNReal_le_iff_le_coe.mpr
      (sub_le_self _ (actual_model_energy_range ⟨H.length γ,H.length_pos γ⟩).1.le)
    exact_mod_cast hm
  have hTest (t : ℝ) (X : Ω) (ht : 0<Z t X) : t≤D X := by
    obtain ⟨γ,hγ⟩ := Finset.card_pos.mp ht
    obtain ⟨hMem,hV⟩ := Finset.mem_filter.mp hγ
    exact hV.trans ((Real.le_coe_toNNReal _).trans (by
      exact_mod_cast (Finset.le_sup (f:=fun γ => Real.toNNReal (1/4-modelEnergy (H.length γ))) hMem)))
  obtain ⟨hI,hLow⟩ := bounded_moment_tail_lower μ D hMeas p b (1/4) hp hb hB hDn hDb
  have hA := (edge_tail_length_integrable_weighted p b hb hB).const_mul δ
  have hZero : (0:ℝ) ∉ uIcc b (1/4) := by
    rw [uIcc_of_le hB.le]
    exact fun h => hb.not_ge h.1
  have hB' : IntegrableOn (fun t : ℝ => β*t^(p-3)) (Ioo b (1/4)) :=
    ((intervalIntegral.intervalIntegrable_rpow (r:=p-3) (a:=b) (b:=1/4)
      (Or.inr hZero)).const_mul β).1.mono_set Ioo_subset_Ioc_self
  have hBound (t : ℝ) (ht : t∈Ioo b (1/4)) :
      δ*(p*t^(p-1)*edgeProfileTailLength t)-β*t^(p-3) ≤
        (p*t^(p-1))*(μ.real {X | t≤D X}) := by
    have hPos : 0<t := hb.trans ht.1
    have hTail := closed_tail_ge_first_minus_pair μ D hMeas (Z t) t
      (fun X => hTest t X) (hFirstI t ht) (hPairI t ht)
    have htTail : δ*edgeProfileTailLength t-(Cpair*c^4/t^2)/2 ≤ μ.real {X | t≤D X} := by
      dsimp only [δ]
      linarith only [hTail,hFirst t ht,hPairs t ht]
    have hMult := mul_le_mul_of_nonneg_left htTail
      (mul_nonneg hp.le (Real.rpow_nonneg hPos.le (p-1)))
    have hE : t^(p-1)/t^2=t^(p-3) := by
      rw [←Real.rpow_natCast t 2,←Real.rpow_sub hPos]
      norm_num
      congr 1
      ring
    convert hMult using 1
    dsimp only [β]
    rw [←hE]
    ring
  have hJoin := setIntegral_mono_on (hA.sub hB') hI measurableSet_Ioo hBound
  change (∫ t in Ioo b (1/4:ℝ),
    δ*(p*t^(p-1)*edgeProfileTailLength t)-β*t^(p-3)) ≤
      ∫ t in Ioo b (1/4:ℝ), (p*t^(p-1))*(μ.real {X | t≤D X}) at hJoin
  rw [integral_sub hA hB',integral_const_mul,integral_const_mul] at hJoin
  exact hJoin.trans hLow

end WP.V5.Stage1.LiteralCutTransplant
