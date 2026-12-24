import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingDense
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.PositiveSignedCutProduct
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.NonleadingPositive

/-! Exact descending partition and mixed WP product at finite positive density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal _root_.Topology

namespace WP.V5.AHPairWindows
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.NSSecond WP.V5.DenseNonsimpleL1 WP.V5.HuangLinearity WP.V5.DenseOverlap
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.OrbitalEndpoint
open WP.V5.CoefficientsVolume

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H)

include hcA W0 Slices N in
/-- The original ordered two-carrier leading stratum gives the printed
signed mixed moment. Its omitted physical stratum has order-g absolute
expectation on the same WP family with the same two rooted fibre tests. -/
theorem original_positive_signed_leading_cut_expectation
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let L := fun i => signedHuangDisjointCutStratumExpectation M Top true (gs i) (ns i) f q T
    let E := fun i => signedHuangDisjointCutStratumExpectation M Top false (gs i) (ns i) f q T
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, |E i| ≤ K * (gs i : ℝ)) ∧
    (∀ᶠ i in atTop,
      (∫ X, disjointTracePairSum (A.model (gs i) (ns i) X) f q T
        ∂wpProbability G (gs i) (ns i)) = L i + E i) ∧
    Tendsto (fun i => L i / (gs i : ℝ) ^ 2) atTop
      (𝓝 (nonsimpleFunctional M lam f T * nonsimpleFunctional M lam q T)) := by
  intro L E
  let fp := fun t => max (f t) 0
  let fn := fun t => max (-f t) 0
  let qp := fun t => max (q t) 0
  let qn := fun t => max (-q t) 0
  let Hfull := fun i => originalHuangSignedDisjointCutExpectation M Top (gs i) (ns i) f q T
  let μ := fun i => wpProbability G (gs i) (ns i)
  let sc := fun i => (G.wpMeasure (gs i) (ns i) (fun _ => 0) univ)⁻¹
  let V (i : ℕ) (p r : ℝ → ℝ) := (sc i * originalHuangDisjointCutVolume M Top (gs i) (ns i) p r T)
  let W (b : Bool) (i : ℕ) (p r : ℝ → ℝ) :=
    (sc i * originalHuangDisjointCutStratumVolume M Top b (gs i) (ns i) p r T)
  have hp : HuangTest fp T B := huangTest_pos_part hf
  have hn : HuangTest fn T B := huangTest_neg_part hf
  have hqP : HuangTest qp T C := huangTest_pos_part hq
  have hqN : HuangTest qn T C := huangTest_neg_part hq
  have hp0 (t : ℝ) : 0 ≤ fp t := le_max_right _ _
  have hn0 (t : ℝ) : 0 ≤ fn t := le_max_right _ _
  have hqP0 (t : ℝ) : 0 ≤ qp t := le_max_right _ _
  have hqN0 (t : ℝ) : 0 ≤ qn t := le_max_right _ _
  have hData (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C)
      (hp0 : ∀ t, 0 ≤ p t) (hr0 : ∀ t, 0 ≤ r t) :
      ∀ᶠ i in atTop, V i p r ≠ ⊤ := by
    obtain ⟨⟨K,_,hL1⟩,_⟩ := original_positive_signed_disjoint_nonsimple_mixed A hcA W0 Slices M N Top
      gs ns hg lam hlam hd p r T B C hp hr
    filter_upwards [hL1,hg.eventually_ge_atTop 3] with i hi hgi
    have hs : Stable (gs i) (ns i) := by unfold Stable; omega
    have hInt := hi.2.1
    have hAll : V i p r = ∫⁻X, ENNReal.ofReal (disjointTracePairSum (A.model (gs i) (ns i) X) p r T) ∂μ i := by
      unfold V sc μ wpProbability
      rw [lintegral_smul_measure,smul_eq_mul,
        original_disjoint_nonsimple_wp_two_root_volume A hcA W0 Slices M N Top hs T hgi
          p r B C hp hr hp0 hr0]
    rw [hAll]
    apply ne_top_of_le_ne_top (ne_top_of_lt ((hasFiniteIntegral_iff_norm _).mp hInt.hasFiniteIntegral))
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have hSum (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C) (i : ℕ) :
      V i p r = W true i p r + W false i p r := by
    unfold V W
    rw [original_huang_disjoint_cut_volume_partition W0 Slices M N Top (gs i) (ns i) p r T B C hp hr,mul_add]
  have hPart (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C)
      (hp0 : ∀ t, 0 ≤ p t) (hr0 : ∀ t, 0 ≤ r t) :
      ∀ᶠ i in atTop, (V i p r).toReal = (W true i p r).toReal + (W false i p r).toReal := by
    filter_upwards [hData p r hp hr hp0 hr0] with i hi
    rw [hSum p r hp hr i] at hi ⊢
    exact ENNReal.toReal_add (ne_top_of_le_ne_top hi le_self_add) (ne_top_of_le_ne_top hi le_add_self)
  have hPol : ∀ᶠ i in atTop, Hfull i = L i+E i := by
    filter_upwards [hPart fp qp hp hqP hp0 hqP0,hPart fp qn hp hqN hp0 hqN0,
      hPart fn qp hn hqP hn0 hqP0,hPart fn qn hn hqN hn0 hqN0] with i hpp hpn hnp hnn
    change (V i fp qp).toReal - (V i fp qn).toReal - (V i fn qp).toReal + (V i fn qn).toReal =
      ((W true i fp qp).toReal - (W true i fp qn).toReal - (W true i fn qp).toReal + (W true i fn qn).toReal) +
      ((W false i fp qp).toReal - (W false i fp qn).toReal - (W false i fn qp).toReal + (W false i fn qn).toReal)
    rw [hpp,hpn,hnp,hnn]
    ring
  have hCusps : ∀ᶠ i in atTop, 1 ≤ ns i := by
    filter_upwards [hd.eventually (eventually_gt_nhds hlam)] with i hi
    by_contra hNo
    have hZero : ns i = 0 := by omega
    simp only [hZero, Nat.cast_zero, zero_div, lt_self_iff_false] at hi
  have hRate (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C)
      (hp0 : ∀ t, 0 ≤ p t) (hr0 : ∀ t, 0 ≤ r t) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, (W false i p r).toReal ≤ K * (gs i : ℝ) := by
    obtain ⟨K, hK, hBound⟩ := original_nonleading_huang_cut_volume_positive_bound
      W0 Slices M N Top gs ns hg lam hlam hd p r T B C hp hr hp0 hr0
    refine ⟨K, hK, ?_⟩
    filter_upwards [hBound, hCusps, hg.eventually_ge_atTop 3] with i hi hni hgi
    have hs : Stable (gs i) (ns i) := by unfold Stable; omega
    have hVol := actual_cusp_volume_positive P G (gs i) (ns i) hs hni
    have hMeasure : G.wpMeasure (gs i) (ns i) (fun _ => 0) univ =
        ENNReal.ofReal (cuspVolume G (gs i) (ns i)) :=
      (ENNReal.ofReal_toReal (G.finite_volume (gs i) (ns i) (fun _ => 0) hs (by simp))).symm
    unfold W sc
    rw [hMeasure, ← ENNReal.ofReal_inv_of_pos hVol]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ K * (gs i : ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  obtain ⟨Kpp, hKpp, hRatePP⟩ := hRate fp qp hp hqP hp0 hqP0
  obtain ⟨Kpn, hKpn, hRatePN⟩ := hRate fp qn hp hqN hp0 hqN0
  obtain ⟨Knp, hKnp, hRateNP⟩ := hRate fn qp hn hqP hn0 hqP0
  obtain ⟨Knn, hKnn, hRateNN⟩ := hRate fn qn hn hqN hn0 hqN0
  let K := Kpp + Kpn + Knp + Knn
  have hK : 0 ≤ K := by unfold K; positivity
  have hErr : ∀ᶠ i in atTop, |E i| ≤ K * (gs i : ℝ) := by
    filter_upwards [hRatePP, hRatePN, hRateNP, hRateNN] with i hpp hpn hnp hnn
    have hSub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
    change |(W false i fp qp).toReal - (W false i fp qn).toReal -
      (W false i fn qp).toReal + (W false i fn qn).toReal| ≤ _
    calc
      _ ≤ |(W false i fp qp).toReal| + |(W false i fp qn).toReal| +
          |(W false i fn qp).toReal| + |(W false i fn qn).toReal| :=
        (abs_add_le _ _).trans (add_le_add ((hSub _ _).trans (add_le_add (hSub _ _) le_rfl)) le_rfl)
      _ ≤ (Kpp * (gs i : ℝ)) + (Kpn * (gs i : ℝ)) +
          (Knp * (gs i : ℝ)) + (Knn * (gs i : ℝ)) := by
        simp only [abs_of_nonneg ENNReal.toReal_nonneg]
        exact add_le_add (add_le_add (add_le_add hpp hpn) hnp) hnn
      _ = _ := by dsimp [K]; ring
  obtain ⟨hPhysical, hLimit⟩ := original_positive_signed_disjoint_cut_expectation
    A hcA W0 Slices M N Top gs ns hg lam hlam hd f q T B C hf hq
  refine ⟨⟨K, hK, hErr⟩, ?_, ?_⟩
  · filter_upwards [hPhysical, hPol] with i h₁ h₂
    exact h₁.trans h₂
  have hScale := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg
  have hSmall : Tendsto (fun i => E i / (gs i : ℝ) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hScale.const_div_atTop K)
    filter_upwards [hErr, hg.eventually_ge_atTop 1] with i hi hgi
    have hgPos : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (gs i : ℝ))]
    exact (div_le_div_of_nonneg_right hi (sq_nonneg _)).trans_eq (by
      rw [Function.comp_apply, pow_two, div_mul_eq_div_div, mul_div_cancel_right₀ _ hgPos.ne'])
  have hLeading := hLimit.sub hSmall
  rw [sub_zero] at hLeading
  apply hLeading.congr'
  filter_upwards [hPol] with i hEq
  change Hfull i / (gs i : ℝ) ^ 2 - E i / (gs i : ℝ) ^ 2 = _
  rw [hEq, ← sub_div, add_sub_cancel_right]

end WP.V5.AHPairWindows
