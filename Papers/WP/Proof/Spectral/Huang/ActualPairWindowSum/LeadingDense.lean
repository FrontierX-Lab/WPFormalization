import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.NonleadingDense

/-! The exact leading physical cut has the original signed mixed cusp limit. -/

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

/-- The signed expectation on one intrinsic cut stratum, normalized by the original WP mass. -/
def signedHuangDisjointCutStratumExpectation (leading : Bool)
    (g n : ℕ) (f q : ℝ → ℝ) (T : ℝ) : ℝ :=
  let fp := fun t => max (f t) 0
  let fn := fun t => max (-f t) 0
  let qp := fun t => max (q t) 0
  let qn := fun t => max (-q t) 0
  let V (p r : ℝ → ℝ) :=
    ((G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
      originalHuangDisjointCutStratumVolume M Top leading g n p r T).toReal
  V fp qp - V fp qn - V fn qp + V fn qn

include hcA W0 Slices N in
/-- The entire intrinsic leading physical cut integral has the original
signed two-test endpoint product, on the same actual WP family. The
literal difference between the full and the leading expectation is o(n²). -/
theorem original_dense_signed_leading_cut_expectation
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let L := fun i => signedHuangDisjointCutStratumExpectation M Top true (gs i) (ns i) f q T
    let J := fun i => ∫ X, disjointTracePairSum (A.model (gs i) (ns i) X) f q T
      ∂wpProbability G (gs i) (ns i)
    Tendsto (fun i => L i/(ns i:ℝ)^2) atTop
        (𝓝 (criticalNonsimpleFunctional M f T*criticalNonsimpleFunctional M q T)) ∧
      Tendsto (fun i => (J i-L i)/(ns i:ℝ)^2) atTop (𝓝 0) := by
  intro L J
  let fp := fun t => max (f t) 0
  let fn := fun t => max (-f t) 0
  let qp := fun t => max (q t) 0
  let qn := fun t => max (-q t) 0
  let Hfull := fun i => originalHuangSignedDisjointCutExpectation M Top (gs i) (ns i) f q T
  let E := fun i => signedHuangDisjointCutStratumExpectation M Top false (gs i) (ns i) f q T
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
    obtain ⟨⟨K,_,hL1⟩,_⟩ := original_dense_signed_disjoint_nonsimple_mixed A hcA W0 Slices M N Top
      gs ns hg hd p r T B C hp hr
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
  have hVan (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C)
      (hp0 : ∀ t, 0 ≤ p t) (hr0 : ∀ t, 0 ≤ r t) :
      Tendsto (fun i => (W false i p r).toReal/(ns i:ℝ)^2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have hBound := original_nonleading_huang_cut_volume_dense_small W0 Slices M N Top
      gs ns hg hd p r T B C hp hr hp0 hr0 (η/2) (by positivity)
    filter_upwards [hBound,hg.eventually_ge_atTop 3,
      (dense_cusps_tendsto gs ns hg hd).eventually_ge_atTop 1] with i hi hgi hni
    have hs : Stable (gs i) (ns i) := by unfold Stable; omega
    have hVol : 0 < cuspVolume G (gs i) (ns i) :=
      actual_cusp_volume_positive P G (gs i) (ns i) hs (by omega)
    have hM : ENNReal.ofReal (cuspVolume G (gs i) (ns i)) =
        G.wpMeasure (gs i) (ns i) (fun _ => 0) univ :=
      ENNReal.ofReal_toReal (G.finite_volume (gs i) (ns i) (fun _ => 0) hs (by simp))
    have hEq :
        (W false i p r).toReal/(ns i:ℝ)^2 =
          (ENNReal.ofReal (((cuspVolume G (gs i) (ns i))⁻¹) / (ns i : ℝ)^2) *
            originalHuangDisjointCutStratumVolume M Top false (gs i) (ns i) p r T).toReal := by
      unfold W sc
      rw [← hM,← ENNReal.ofReal_inv_of_pos hVol,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hVol.le),ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (inv_nonneg.mpr hVol.le) (sq_nonneg _))]
      ring
    rw [Real.dist_eq,sub_zero,hEq,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (show _ ≤ η/2 from by
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ η/2 by positivity)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_lt (by linarith)
  have hzero : Tendsto (fun i => E i/(ns i:ℝ)^2) atTop (𝓝 0) := by
    have hTotal := ((hVan fp qp hp hqP hp0 hqP0).sub (hVan fp qn hp hqN hp0 hqN0)).sub
      (hVan fn qp hn hqP hn0 hqP0)
    have h := hTotal.add (hVan fn qn hn hqN hn0 hqN0)
    simp only [sub_zero,zero_add] at h
    apply h.congr
    intro i
    change _ = ((W false i fp qp).toReal - (W false i fp qn).toReal -
      (W false i fn qp).toReal + (W false i fn qn).toReal)/(ns i:ℝ)^2
    rw [add_div,sub_div,sub_div]
  obtain ⟨hExact,hLim⟩ := original_dense_signed_disjoint_cut_expectation A hcA W0 Slices M N Top
    gs ns hg hd f q T B C hf hq
  constructor
  · have h := hLim.sub hzero
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hPol] with i hi
    change Hfull i/(ns i:ℝ)^2 - E i/(ns i:ℝ)^2 = _
    rw [← sub_div,hi,add_sub_cancel_right]
  · apply hzero.congr'
    filter_upwards [hPol,hExact] with i hi he
    change J i = Hfull i at he
    rw [he,hi,add_sub_cancel_left]

end WP.V5.AHPairWindows
