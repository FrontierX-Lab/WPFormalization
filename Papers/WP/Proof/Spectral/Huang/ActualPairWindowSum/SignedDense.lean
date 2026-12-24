import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.ExactWP

/-! The actual polarized disjoint volume integral at the cusp endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal _root_.Topology

namespace WP.V5.AHPairWindows
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.NSSecond WP.V5.DenseNonsimpleL1 WP.V5.HuangLinearity
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.OrbitalEndpoint

private theorem primitive_eq_pos_sub_neg (B : BorderedGeometry.{u,v})
    (γ : B.curves.Primitive) (f : ℝ → ℝ) (T : ℝ) :
    primitiveWeight B f T γ =
      primitiveWeight B (fun t => max (f t) 0) T γ -
      primitiveWeight B (fun t => max (-f t) 0) T γ := by
  refine (congrArg (fun h => primitiveWeight B h T γ) (test_eq_pos_sub_neg f)).trans ?_
  simp only [primitiveWeight,Pi.sub_apply,mul_sub,sub_div,Finset.sum_sub_distrib]

private theorem disjoint_pair_polarization (B : BorderedGeometry.{u,v})
    (f q : ℝ → ℝ) (T : ℝ) :
    let fp := fun t => max (f t) 0
    let fn := fun t => max (-f t) 0
    let qp := fun t => max (q t) 0
    let qn := fun t => max (-q t) 0
    disjointTracePairSum B f q T = disjointTracePairSum B fp qp T -
      disjointTracePairSum B fp qn T - disjointTracePairSum B fn qp T +
      disjointTracePairSum B fn qn T := by
  intro fp fn qp qn
  unfold disjointTracePairSum
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro δ _
  split_ifs
  · rw [primitive_eq_pos_sub_neg B γ.val f T,primitive_eq_pos_sub_neg B δ.val q T]
    dsimp only [fp,fn,qp,qn]
    ring
  · ring

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H)

/-- The signed disjoint volume expectation is the polarization of the
four physical cut integrals for the same actual ambient source. -/
def originalHuangSignedDisjointCutExpectation (g n : ℕ) (f q : ℝ → ℝ) (T : ℝ) : ℝ :=
  let fp := fun t => max (f t) 0
  let fn := fun t => max (-f t) 0
  let qp := fun t => max (q t) 0
  let qn := fun t => max (-q t) 0
  let V (p r : ℝ → ℝ) :=
    ((G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
      originalHuangDisjointCutVolume M Top g n p r T).toReal
  V fp qp - V fp qn - V fn qp + V fn qn

include hcA W0 Slices N in
/-- The true signed disjoint Huang sum equals its original finite
physical volume integral, whose dense limit is the signed mixed first
moment product for the very same two tests. -/
theorem original_dense_signed_disjoint_cut_expectation
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    (∀ᶠ i in atTop,
      (∫ X, disjointTracePairSum (A.model (gs i) (ns i) X) f q T
         ∂wpProbability G (gs i) (ns i)) =
        originalHuangSignedDisjointCutExpectation M Top (gs i) (ns i) f q T) ∧
    Tendsto (fun i => originalHuangSignedDisjointCutExpectation M Top (gs i) (ns i) f q T /
      (ns i : ℝ)^2) atTop
      (𝓝 (criticalNonsimpleFunctional M f T*criticalNonsimpleFunctional M q T)) := by
  let fp := fun t => max (f t) 0
  let fn := fun t => max (-f t) 0
  let qp := fun t => max (q t) 0
  let qn := fun t => max (-q t) 0
  have hp : HuangTest fp T B := huangTest_pos_part hf
  have hn : HuangTest fn T B := huangTest_neg_part hf
  have hqP : HuangTest qp T C := huangTest_pos_part hq
  have hqN : HuangTest qn T C := huangTest_neg_part hq
  have hInt (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C) :
      ∀ᶠ i in atTop, Integrable (fun X => disjointTracePairSum (A.model (gs i) (ns i) X) p r T)
        (wpProbability G (gs i) (ns i)) := by
    obtain ⟨⟨K,_,hData⟩,_⟩ := original_dense_signed_disjoint_nonsimple_mixed A hcA W0 Slices M N Top
      gs ns hg hd p r T B C hp hr
    exact hData.mono (fun _ h => h.2.1)
  have hEq : ∀ᶠ i in atTop,
      (∫ X, disjointTracePairSum (A.model (gs i) (ns i) X) f q T
         ∂wpProbability G (gs i) (ns i)) =
        originalHuangSignedDisjointCutExpectation M Top (gs i) (ns i) f q T := by
    filter_upwards [hg.eventually_ge_atTop 3,hInt fp qp hp hqP,hInt fp qn hp hqN,
      hInt fn qp hn hqP,hInt fn qn hn hqN] with i hi hpp hpn hnp hnn
    have hs : Stable (gs i) (ns i) := by unfold Stable; omega
    let μ := wpProbability G (gs i) (ns i)
    have hConvert (p r : ℝ → ℝ) (hp : HuangTest p T B) (hr : HuangTest r T C)
        (hp0 : ∀ t, 0 ≤ p t) (hr0 : ∀ t, 0 ≤ r t)
        (hI : Integrable (fun X => disjointTracePairSum (A.model (gs i) (ns i) X) p r T) μ) :
        (∫ X, disjointTracePairSum (A.model (gs i) (ns i) X) p r T ∂μ) =
        ((G.wpMeasure (gs i) (ns i) (fun _ => 0) univ)⁻¹ *
          originalHuangDisjointCutVolume M Top (gs i) (ns i) p r T).toReal := by
      have hnon (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :
          0 ≤ disjointTracePairSum (A.model (gs i) (ns i) X) p r T := by
        unfold disjointTracePairSum
        apply Finset.sum_nonneg
        intro γ _
        apply Finset.sum_nonneg
        intro δ _
        split_ifs
        · exact mul_nonneg (primitiveWeight_nonnegative _ _ _ hp0 γ.val)
            (primitiveWeight_nonnegative _ _ _ hr0 δ.val)
        · exact le_rfl
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnon) hI.aestronglyMeasurable]
      unfold μ wpProbability
      rw [lintegral_smul_measure,smul_eq_mul,
        original_disjoint_nonsimple_wp_two_root_volume A hcA W0 Slices M N Top hs T hi
          p r B C hp hr hp0 hr0]
    have hp0 (t : ℝ) : 0 ≤ fp t := le_max_right _ _
    have hn0 (t : ℝ) : 0 ≤ fn t := le_max_right _ _
    have hqP0 (t : ℝ) : 0 ≤ qp t := le_max_right _ _
    have hqN0 (t : ℝ) : 0 ≤ qn t := le_max_right _ _
    have he (X) := disjoint_pair_polarization (A.model (gs i) (ns i) X) f q T
    dsimp only at he
    simp_rw [he]
    change (∫ X, disjointTracePairSum (A.model (gs i) (ns i) X) fp qp T -
      disjointTracePairSum (A.model (gs i) (ns i) X) fp qn T -
      disjointTracePairSum (A.model (gs i) (ns i) X) fn qp T +
      disjointTracePairSum (A.model (gs i) (ns i) X) fn qn T ∂μ) = _
    have hA := integral_add ((hpp.sub hpn).sub hnp) hnn
    have hS := integral_sub (hpp.sub hpn) hnp
    simp only [Pi.sub_apply] at hA hS
    rw [hA,hS,integral_sub hpp hpn,
      hConvert fp qp hp hqP hp0 hqP0 hpp,hConvert fp qn hp hqN hp0 hqN0 hpn,
      hConvert fn qp hn hqP hn0 hqP0 hnp,hConvert fn qn hn hqN hn0 hqN0 hnn]
    rfl
  refine ⟨hEq,?_⟩
  apply (original_dense_signed_disjoint_nonsimple_mixed A hcA W0 Slices M N Top
    gs ns hg hd f q T B C hf hq).2.congr'
  filter_upwards [hEq] with i hi
  rw [hi]

end WP.V5.AHPairWindows
