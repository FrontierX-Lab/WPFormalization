import Papers.WP.Proof.Spectral.EisensteinResidue.ActualResidueLimit
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.GraphHorocycleAverage

/-! The analytic rescaled graph remainder gives the literal height-one
scattering germ also at real parameters beside a possible residue pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

open Filter Set MeasureTheory Metric
open scoped Topology MatrixGroups UpperHalfPlane ENNReal ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The original complex scalar multiplication of the height-one entry has
an analytic representative on a punctured neighbourhood of the real pole. -/
theorem exists_actual_height_one_scaled_residue_germ
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) {T : ℝ} (hT : C.height j<T)
    (hCut : ∀ z (t : ℝ), t∈Icc 0 1 → originalIncomingCuspWave Γ C j z T
      (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1,by norm_num⟩)=0)
    (σ : ℝ) (hσ : 1/2<σ) (U : ℂ → V×V) (hU : AnalyticAt ℂ U (σ:ℂ))
    (hNear : ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 → U s∈(laplacian Γ hG).graph ∧
      ((U s).1 : Q→ℂ) =ᵐ[μ] (s-(σ:ℂ)) • (E j s-originalIncomingCuspWave Γ C j s T)) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g (σ:ℂ) ∧
      (fun s => (s-(σ:ℂ))*scatteringMatrix Γ C E s i j) =ᶠ[𝓝[≠] (σ:ℂ)] g := by
  classical
  let A := laplacian Γ hG
  let b (s : ℂ) := originalIncomingCuspWave Γ C j s T
  let δ : ℂ := if i=j then 1 else 0
  let y : {a : ℝ // 0<a} := ⟨1,by norm_num⟩
  obtain ⟨L,hL⟩ := exists_actual_graph_horocycle_average Γ hG hArea (C.scaling i) y
  obtain ⟨K,hK,_⟩ := exists_extension_norm_eq A.graph L
  let g (s : ℂ) := K (U s)-(s-(σ:ℂ))*δ
  have hg : AnalyticAt ℂ g (σ:ℂ) := ((K.analyticAt (U (σ:ℂ))).comp hU).sub
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
  let Params (s : ℂ) : Prop := 1/2<s.re ∧ AnalyticAt ℂ U s ∧
    (s≠(σ:ℂ) → s.im≠0 → U s∈A.graph ∧ ((U s).1 : Q→ℂ) =ᵐ[μ] (s-(σ:ℂ)) • (E j s-b s))
  have hParams : ∀ᶠ s in 𝓝 (σ:ℂ), Params s := by
    have hR : ∀ᶠ s in 𝓝 (σ:ℂ), 1/2<s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ)
    have hN := eventually_nhdsWithin_iff.mp hNear
    filter_upwards [hR,hU.eventually_analyticAt,hN] with s hs ha hg
    exact ⟨hs,ha,fun hn => hg hn⟩
  obtain ⟨r,hr,hBall⟩ := eventually_nhds_iff_ball.mp hParams
  let B := ball (σ:ℂ) r
  have hσB : (σ:ℂ)∈B := mem_ball_self hr
  have hσNear : ∀ᶠ z in 𝓝 (σ:ℂ), z∈B := isOpen_ball.mem_nhds hσB
  have hG' (s : ℂ) (hs : s∈B) (hne : s≠(σ:ℂ)) : U s∈A.graph := by
    by_cases h : s.im≠0
    · exact ((hBall s hs).2.2 hne h).1
    · have hsre : (s.re:ℂ)=s := by
        apply Complex.ext
        · simp
        · simpa using (not_ne_iff.mp h).symm
      let Vary (t : ℝ) := (s.re:ℂ)+(t:ℂ)*Complex.I
      have ht : Tendsto Vary (𝓝[>] (0:ℝ)) (𝓝[≠] s) := hsre ▸ upper_imaginary_segment_tendsto s.re
      have hBS : ∀ᶠ z in 𝓝 s, z∈B := isOpen_ball.mem_nhds hs
      have hsN : ∀ᶠ z in 𝓝 s, z∈B ∧ z≠(σ:ℂ) := hBS.and
        (isClosed_singleton.isOpen_compl.mem_nhds hne)
      have huT : Tendsto (fun t => U (Vary t)) (𝓝[>] (0:ℝ)) (𝓝 (U s)) :=
        (hBall s hs).2.1.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
      apply (laplacian_isClosed Γ hG).mem_of_tendsto huT
      filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually hsN,self_mem_nhdsWithin] with t ht htp
      have htIm : (Vary t).im≠0 := by simpa [Vary,Complex.add_im,Complex.mul_im] using (ne_of_gt htp : t≠0)
      exact ((hBall _ ht.1).2.2 ht.2 htIm).1
  have hPoint (p : Q) (s : ℂ) (hs : s∈B) (hne : s≠(σ:ℂ))
      (w : Q→ℂ) (hw : Continuous w) (hwAe : w=ᵐ[μ] ((U s).1 : Q→ℂ)) :
      (s-(σ:ℂ))*E j s p=w p+(s-(σ:ℂ))*b s p := by
    obtain ⟨J,hJ⟩ := exists_actual_graph_point_evaluation Γ hG hArea p
    obtain ⟨J',hJ',_⟩ := exists_extension_norm_eq A.graph J
    let f (z : ℂ) := (z-(σ:ℂ))*E j z p
    let k (z : ℂ) := J' (U z)+(z-(σ:ℂ))*b z p
    have hf (z : ℂ) : MeromorphicAt f z := (analyticAt_id.sub analyticAt_const).meromorphicAt.fun_mul
      ((hE.2.1 j p (mem_univ z)).meromorphicAt)
    have hk (z : ℂ) (hz : z∈B) : AnalyticAt ℂ k z :=
      ((J'.analyticAt (U z)).comp (hBall z hz).2.1).add
        ((analyticAt_id.sub analyticAt_const).mul (original_incoming_cusp_wave_analyticAt Γ C j hT p z))
    have hSame : f =ᶠ[𝓝[≠] (σ:ℂ)] k := by
      apply real_axis_meromorphic_germ_eq_of_nonreal _ _ σ (hf _) (hk _ hσB).meromorphicAt
      filter_upwards [hσNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz' hIm
      obtain ⟨hGz,hUz⟩ := (hBall z hz).2.2 hz' hIm
      obtain ⟨hE',_,_⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea z (hBall z hz).1 hIm hT
      have hCont : Continuous ((z-(σ:ℂ)) • (E j z-b z)) :=
        ((continuous_of_zeroExtendedLift_continuousOn Γ hE'.continuousOn).sub
          (continuous_of_zeroExtendedLift_continuousOn Γ
            (original_incoming_cusp_wave_smooth Γ C j z hT).continuousOn)).const_smul _
      have hVal := (hJ' ⟨U z,hGz⟩).trans (hJ ⟨U z,hGz⟩ _ hCont hUz.symm)
      change (z-(σ:ℂ))*E j z p=J' (U z)+(z-(σ:ℂ))*b z p
      rw [hVal]
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    have hM : MeromorphicOn (f-k) B := fun z hz => (hf z).sub (hk z hz).meromorphicAt
    have hTop : meromorphicOrderAt (f-k) (σ:ℂ)=⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [hSame] with z hz
      exact sub_eq_zero.mpr hz
    have hZeroAtS := meromorphicOrderAt_eq_top_iff.mp
      (hM.meromorphicOrderAt_eq_top_of_isPreconnected (convex_ball _ _).isPreconnected hσB hs hTop)
    let rep (z : ℂ) := k z/(z-(σ:ℂ))
    have hRepA : AnalyticAt ℂ rep s := (hk s hs).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)
    have hRep : (fun z => E j z p) =ᶠ[𝓝[≠] s] rep := by
      have hNZ : ∀ᶠ z in 𝓝 s, z≠(σ:ℂ) := isClosed_singleton.isOpen_compl.mem_nhds hne
      filter_upwards [hZeroAtS,hNZ.filter_mono nhdsWithin_le_nhds] with z hz hz0
      have he : (z-(σ:ℂ))*E j z p=k z := sub_eq_zero.mp hz
      exact (eq_div_iff (sub_ne_zero.mpr hz0)).mpr (by rwa [mul_comm])
    have hEq := ((hE.2.1 j p (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hRepA.meromorphicNFAt).mp hRep |>.eq_of_nhds
    have hSg := hG' s hs hne
    have hVal : J' (U s)=w p := (hJ' ⟨U s,hSg⟩).trans (hJ ⟨U s,hSg⟩ w hw hwAe)
    change (s-(σ:ℂ))*E j s p=w p+(s-(σ:ℂ))*b s p
    rw [hEq]
    change (s-(σ:ℂ))*(k s/(s-(σ:ℂ)))=_
    rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    simp only [k,hVal]
  refine ⟨g,hg,?_⟩
  filter_upwards [hσNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hne
  obtain ⟨w,hw,hwae⟩ := actual_graph_pair_has_continuous_representative Γ hG (U s) (hG' s hs hne)
  have hK' : K (U s)=∫ t in Icc (0:ℝ) 1,w (Cusps.horocyclePoint Γ (C.scaling i) t y) :=
    (hK ⟨U s,hG' s hs hne⟩).trans (hL ⟨U s,hG' s hs hne⟩ w hw hwae)
  have hInt : (s-(σ:ℂ))*(∫ t in Icc (0:ℝ) 1,E j s (Cusps.horocyclePoint Γ (C.scaling i) t y)) = K (U s) := by
    rw [←integral_const_mul,hK']
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change (s-(σ:ℂ))*E j s (Cusps.horocyclePoint Γ (C.scaling i) t y)=
      w (Cusps.horocyclePoint Γ (C.scaling i) t y)
    rw [hPoint _ s hs hne w hw hwae]
    simp [b,y,hCut s t ht]
  change (s-(σ:ℂ))*((∫ t in Icc (0:ℝ) 1,E j s (Cusps.horocyclePoint Γ (C.scaling i) t y))-δ)=g s
  rw [mul_sub,hInt]

#print axioms exists_actual_height_one_scaled_residue_germ

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
