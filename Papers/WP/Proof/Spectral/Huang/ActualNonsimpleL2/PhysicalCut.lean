import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.ExactLimit
import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.ExactVolume
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Envelope
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.ExactWP
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairWP

/-! The original nonsimple second moment on the actual WP law, obtained
from the exact physical cut and the finite-density planar coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace WP.V5.NonsimpleL2
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalS2 WP.V5.AHS2CurrentJoin
open WP.V5.AHPairWindows WP.V5.AHJointKernel WP.V5.NonsimpleFirstMean WP.V5.CoefficientsVolume
open WP.V5.OrbitalPartition WP.V5.NSSecond

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H)

private theorem support_floor_le_area_cap (T : ℝ) (hT : 0≤T) :
    ⌊2*T/Real.pi⌋₊ ≤ WP.V5.Stage1.JointTopology.eulerCap (4*T) := by
  unfold WP.V5.Stage1.JointTopology.eulerCap
  rw [max_eq_left (show 0≤4*T by positivity),show 4*T/(2*Real.pi)=2*T/Real.pi by ring]
  exact Nat.floor_le_ceil _

include W₀ Slices N in
/-- The actual ordered physical Huang cut integral gives the printed square
of the nonsimple functional after normalization by WP mass and genus squared. -/
theorem original_normalized_disjoint_cut_volume_tendsto
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀s,0≤f s) :
    Tendsto (fun i=>(((originalHuangDisjointCutVolume M Top (gs i) (ns i) f f T) /
      ENNReal.ofReal (cuspVolume G (gs i) (ns i))) / ENNReal.ofReal ((gs i:ℝ)^2)).toReal)
      atTop (𝓝 ((nonsimpleFunctional M lam f T)^2)) := by
  let m := WP.V5.Stage1.JointTopology.eulerCap (4*T)
  let Q := (Finset.range (m+3)).product (Finset.range (m+3))
  have hm : ⌊2*T/Real.pi⌋₊ ≤ m := support_floor_le_area_cap T hf.1
  have hQ : finiteTypeSet T ⊆ Q := by
    intro q hq
    have h := Finset.mem_product.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h.1; omega),
      Finset.mem_range.mpr (by have := Finset.mem_range.mp h.2; omega)⟩
  have hV := actual_finite_box_mean_tendsto_omega_sq M W₀ Slices N Q (m+3) (by omega)
    gs ns hg lam hlam hd f T B hf hpos hQ
  have hCusps : ∀ᶠi in atTop,1≤ns i := by
    filter_upwards [hd.eventually (eventually_gt_nhds hlam)] with i hi
    by_contra h
    have hz : ns i=0 := by omega
    simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hi
  apply hV.congr'
  filter_upwards [hCusps,hg.eventually_ge_atTop (2*(m+2)+1)] with i hn hLarge
  have hs : Stable (gs i) (ns i) := by unfold Stable; omega
  have hv := actual_cusp_volume_positive P G (gs i) (ns i) hs hn
  let V := ∑q₀∈Q,∑q₁∈Q,∑z₀:Fin (m+3),∑z₁:Fin (m+3),
    genusMeanContribution M q₀ q₁ z₀.val z₁.val f T (gs i) (ns i)
  have hVnonneg : 0≤V :=
    Finset.sum_nonneg (fun q₀ _=>Finset.sum_nonneg (fun q₁ _=>Finset.sum_nonneg (fun z₀ _=>
      Finset.sum_nonneg (fun z₁ _=>genus_mean_nonnegative M q₀ q₁ z₀.val z₁.val (gs i) (ns i) f T hpos))))
  change V = _
  have hExact := original_huang_disjoint_cut_volume_eq_joint_types W₀ Slices M N Top (gs i) (ns i)
    f f T B B hf hf hpos hpos (show 2*(m+2)<gs i by omega)
  have hNorm := normalized_finite_type_sum_eq M W₀ Slices N (m:=m) hv (by omega) (by omega)
    f T B hm hf hpos
  rw [hExact,hNorm,ENNReal.toReal_ofReal hVnonneg]

include hcA W₀ Slices N Top in
/-- The actual nonsimple square has the original squared limit from the
physical cut integral. The previous moment bound supplies square
integrability, and the true diagonal/intersection mean supplies an order-genus error. -/
theorem original_nonsimple_second_moment_from_physical_cut
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀s,0≤f s) :
    Tendsto (fun i => ∫ X, (nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(gs i:ℝ))^2
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 ((nonsimpleFunctional M lam f T)^2)) := by
  let X i := G.Moduli (gs i) (ns i) (fun _=>0)
  let μ i := wpProbability G (gs i) (ns i)
  let F i (x : X i) := nonsimpleOrbital (A.model (gs i) (ns i) x) f T/(gs i:ℝ)
  let D i (x : X i) := disjointTracePairSum (A.model (gs i) (ns i) x) f f T/(gs i:ℝ)^2
  let E i (x : X i) := intersectingPairSum (A.model (gs i) (ns i) x) f f T/(gs i:ℝ)^2
  let V i := ((originalHuangDisjointCutVolume M Top (gs i) (ns i) f f T /
    ENNReal.ofReal (cuspVolume G (gs i) (ns i))) / ENNReal.ofReal ((gs i:ℝ)^2)).toReal
  obtain ⟨_U,_L,_hU,_hL,hEnvelope⟩ := original_second_moment_envelope A hcA W₀ Slices M N Top
    gs ns hg lam hlam hd f T B hf hpos
  obtain ⟨K,G₀,_hK,hG₀,hOverlap⟩ := actual_intersectingPairSum_wp_integrable_and_bound
    A Top hcA W₀ Slices T (lam/2) (lam+1) hf.1 (by linarith) (by linarith)
  have hRat : ∀ᶠi in atTop,(ns i:ℝ)/(gs i:ℝ)∈Icc (lam/2) (lam+1) :=
    hd.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hSplit (i : ℕ) (x : X i) : (F i x)^2 = D i x+E i x := by
    unfold F D E
    rw [disjointTracePairSum_eq_product_sub_overlap,←add_div,sub_add_cancel,div_pow,pow_two]
  have hData : ∀ᶠi in atTop, Integrable (D i) (μ i) ∧ Integrable (E i) (μ i) ∧
      (∫x,D i x ∂μ i)=V i ∧ |∫x,E i x ∂μ i|≤K*B*B/(gs i:ℝ) := by
    filter_upwards [hEnvelope,hRat,hg.eventually_ge_atTop G₀] with i hF hWindow hg₀
    have hg₃ : 3≤gs i := hG₀.trans hg₀
    have hgPos : 0<(gs i:ℝ) := by exact_mod_cast (show 0<gs i by omega)
    have hs : Stable (gs i) (ns i) := by unfold Stable; omega
    have hVolume : G.wpMeasure (gs i) (ns i) (fun _=>0) univ = ENNReal.ofReal (cuspVolume G (gs i) (ns i)) :=
      (ENNReal.ofReal_toReal (G.finite_volume _ _ _ hs (by simp))).symm
    obtain ⟨hInt,hBound⟩ := hOverlap (gs i) (ns i) hs hg₀ hWindow f f B B
      hf.2.1 hf.2.1 hf.2.2.1 hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.1
    have hEI : Integrable (E i) (μ i) := hInt.div_const _
    have hDI : Integrable (D i) (μ i) := (hF.2.2.1.sub hEI).congr
      (Eventually.of_forall (fun x=>by change (F i x)^2-E i x=D i x; rw [hSplit,add_sub_cancel_right]))
    have hNonneg (x : X i) : 0≤D i x := by
      apply div_nonneg _ (sq_nonneg _)
      unfold disjointTracePairSum
      apply Finset.sum_nonneg
      intro γ _
      apply Finset.sum_nonneg
      intro δ _
      split_ifs
      · exact mul_nonneg (primitiveWeight_nonnegative _ _ _ hpos γ.val)
          (primitiveWeight_nonnegative _ _ _ hpos δ.val)
      · exact le_rfl
    refine ⟨hDI,hEI,?_,?_⟩
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hNonneg) hDI.aestronglyMeasurable]
      change (∫⁻x,ENNReal.ofReal (disjointTracePairSum (A.model (gs i) (ns i) x) f f T/
        (gs i:ℝ)^2) ∂μ i).toReal=V i
      simp_rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hgPos),div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hgPos)).ne')]
      unfold μ wpProbability V
      rw [lintegral_smul_measure,smul_eq_mul,
        original_disjoint_nonsimple_wp_two_root_volume A hcA W₀ Slices M N Top hs T hg₃
          f f B B hf hf hpos hpos,hVolume]
      congr 1
      simp only [div_eq_mul_inv]
      ac_rfl
    · change |∫x,intersectingPairSum (A.model (gs i) (ns i) x) f f T/(gs i:ℝ)^2 ∂μ i|≤_
      rw [integral_div,abs_div,abs_of_nonneg (sq_nonneg (gs i:ℝ))]
      refine (div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hBound) (sq_nonneg _)).trans_eq ?_
      rw [pow_two,div_mul_eq_div_div,mul_div_cancel_right₀ _ hgPos.ne']
  have hScale := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hg
  have hError : Tendsto (fun i=>∫x,E i x ∂μ i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hScale.const_div_atTop (K*B*B))
    filter_upwards [hData] with i hi
    simpa only [Function.comp_apply,Real.norm_eq_abs] using hi.2.2.2
  have hV : Tendsto V atTop (𝓝 ((nonsimpleFunctional M lam f T)^2)) :=
    original_normalized_disjoint_cut_volume_tendsto A hcA W₀ Slices M N Top gs ns hg lam hlam hd f T B hf hpos
  have ht := hV.add hError
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hData] with i hi
  change V i+(∫x,E i x ∂μ i)=∫x,(F i x)^2 ∂μ i
  simp_rw [hSplit]
  rw [integral_add hi.1 hi.2.1,hi.2.2.1]

include hcA W₀ Slices N Top in
/-- Center the actual nonsimple orbital statistic using its exactly
identified physical cut second moment and the original first mean. -/
theorem original_nonsimple_centered_l2_from_physical_cut
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀s,0≤f s) :
    Tendsto (fun i => ∫ X, (nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(gs i:ℝ)-
      nonsimpleFunctional M lam f T)^2 ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨_U,_L,_hU,_hL,hData⟩:=original_second_moment_envelope A hcA W₀ Slices M N Top
    gs ns hg lam hlam hd f T B hf hpos
  have hSecond:=original_nonsimple_second_moment_from_physical_cut A hcA W₀ Slices M N Top
    gs ns hg lam hlam hd f T B hf hpos
  exact centered_square_tendsto_of_upper _ _ _ _ _
    (original_nonsimple_first_mean A hcA W₀ Slices M N Top gs ns hg lam hlam hd f T B hf hpos)
    hSecond le_rfl (hData.mono (fun _ h=>⟨h.1,h.2.1,h.2.2.1,le_rfl⟩))

end WP.V5.NonsimpleL2
