import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalScatteringHeightOne
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalGraphPoleRemoval
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicGraphPointwise
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMeromorphicScatteringFamily
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergCommonBandGerm

/-! A normal original critical Eisenstein graph germ has the computed
scattering coefficient and all physical cusp means on one parameter ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set Filter MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.FermiCollar
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualPDE.L2Space Γ

/-- The literal normalized column of the continued original graph has
its actual physical mean and exact computed scattering coefficients. -/
theorem exists_original_maass_selberg_regular_graph_germ
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T Y : ℝ} (hT : ∀ i, C.height i<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hCut : ∀ i l s (t : ℝ), t∈Icc 0 1 → originalIncomingCuspWave Γ C l s T
      (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1,by norm_num⟩)=0)
    (s₀ : ℂ) (hs₀ : s₀.re=1/2) :
    ∃ (r : ℝ) (G : ℂ→V×V) (F : Fin C.count→ℂ→V) (U : ℂ→Q→ℂ),
      0<r ∧ AnalyticOnNhd ℂ G (ball s₀ r) ∧
      (∀ i z, AnalyticAt ℂ (F i) z ∧
        (F i z : Q→ℂ)=ᵐ[μ] explicitActualCuspForce Γ C i z T) ∧
      (∀ i, AnalyticOnNhd ℂ (fun s => scatteringMatrix Γ C E s i j) (ball s₀ r)) ∧
      ∀ s∈ball s₀ r,
        G s∈(laplacian Γ hG).graph ∧
        (G s).2=(s*(1-s)) • (G s).1-F j s-
          ∑ i,scatteringMatrix Γ C E s i j • F i (1-s) ∧
        Continuous (U s) ∧ U s=ᵐ[μ] ((G s).1 : Q→ℂ) ∧
        (∀ p, E j s p=U s p+originalIncomingCuspWave Γ C j s T p+
          ∑ i,scatteringMatrix Γ C E s i j*originalIncomingCuspWave Γ C i (1-s) T p) ∧
        ∀ (i : Fin C.count) (y : {y : ℝ // 0<y}), C.height i<y.val →
          (∫ x in Icc (0:ℝ) 1,U s (Cusps.horocyclePoint Γ (C.scaling i) x y))=
            (1-(Real.smoothTransition (y.val-T):ℂ))*
              ((if i=j then (y.val:ℂ)^s else 0)+
                scatteringMatrix Γ C E s i j*(y.val:ℂ)^(1-s)) := by
  classical
  let A := laplacian Γ hG
  obtain ⟨B,P,F,hB,hPM,hForce,hGraph,hZero,hEq,hRight⟩ :=
    exists_original_meromorphic_scattering_family Γ C hG hArea E hE hT hYT hY hDeep
  let β (s : ℂ) (i : Fin C.count) := B s i j
  let Pj (s : ℂ) := P s j
  have hGj (s : ℂ) := (hGraph s).mono fun _ h => h j
  obtain ⟨W,hW,hWg⟩ := original_critical_eisenstein_graph_and_coefficients_extend Γ C hG hArea
    E hE j hT hYT hY hDeep F (fun i s => (hForce i s).1) β (fun i => hB i j)
    Pj (hPM j) hGj (fun s => hZero s j) (fun s => hEq s j) (hRight j) s₀ hs₀
  obtain ⟨ℓ,hℓ,hℓg⟩ := exists_meromorphic_graph_eisenstein_point_evaluations Γ C hG hArea
    E hE j hT β (fun i => hB i j) Pj (hPM j) hGj (hRight j)
  let G (s : ℂ) := (W s).1
  let Φ (s : ℂ) (i : Fin C.count) := scatteringMatrix Γ C E s i j
  have hΦ (i : Fin C.count) : AnalyticAt ℂ (fun s => Φ s i) s₀ ∧
      (fun s => Φ s i)=ᶠ[𝓝[≠] s₀] (fun s => β s i) := by
    obtain ⟨L,hL,_,_,_,hLg⟩ := exists_original_scattering_average_germ Γ C hG hArea hE
      i j hT hYT hY hDeep (hCut i) β (hB i j) Pj (hPM j) hGj
      (fun s => hZero s j) (hRight j)
    exact original_scattering_height_one_analytic_of_graph Γ C hG hE i j hT (hCut i)
      β Pj s₀ (hGj s₀) W hW hWg L hL (hLg s₀) ℓ hℓ hℓg
  have hW₀ (i : Fin C.count) : AnalyticAt ℂ (fun s => (W s).2 i) s₀ :=
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin C.count => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp hW)
  have hMatch (i : Fin C.count) : (fun s => Φ s i)=ᶠ[𝓝 s₀] (fun s => (W s).2 i) := by
    apply ((hΦ i).1.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hW₀ i).meromorphicNFAt).mp
    filter_upwards [(hΦ i).2,hWg] with s hs he
    exact hs.trans (congrArg (fun z : (V×V)×(Fin C.count→ℂ) => z.2 i) he)
  have hOff : ∀ᶠ s in 𝓝 s₀, s≠s₀ → Pj s∈A.graph ∧ (Pj s,β s)=W s := by
    filter_upwards [eventually_nhdsWithin_iff.mp ((hGj s₀).and hWg)] with s hs hne
    exact hs (by simpa only [mem_compl_iff,mem_singleton_iff] using hne)
  obtain ⟨r,hr,hBall⟩ := eventually_nhds_iff_ball.mp
    (hW.eventually_analyticAt.and (hOff.and
      (eventually_all.mpr fun i => ((hΦ i).1.eventually_analyticAt).and (hMatch i))))
  have hWA : AnalyticOnNhd ℂ W (ball s₀ r) := fun z hz => (hBall z hz).1
  have hGA : AnalyticOnNhd ℂ G (ball s₀ r) := fun z hz => analyticAt_fst.comp (hWA z hz)
  have hΦA (i : Fin C.count) : AnalyticOnNhd ℂ (fun s => Φ s i) (ball s₀ r) :=
    fun z hz => ((hBall z hz).2.2 i).1
  have hΦEq (z : ℂ) (hz : z∈ball s₀ r) (i : Fin C.count) : Φ z i=(W z).2 i :=
    ((hBall z hz).2.2 i).2
  have hsB : s₀∈ball s₀ r := mem_ball_self hr
  have hG₀ : AnalyticAt ℂ G s₀ := hGA s₀ hsB
  have hGraph₀ : G s₀∈A.graph := by
    apply (laplacian_isClosed Γ hG).mem_of_tendsto (b:=𝓝[≠] s₀) hG₀.continuousAt.continuousWithinAt
    filter_upwards [hGj s₀,hWg] with z hz he
    change (W z).1∈A.graph
    rw [←congrArg Prod.fst he]
    exact hz
  have hGB (z : ℂ) (hz : z∈ball s₀ r) : G z∈A.graph := by
    by_cases hn : z=s₀
    · simpa only [hn] using hGraph₀
    · obtain ⟨hzG,he⟩ := (hBall z hz).2.1 hn
      change (W z).1∈A.graph
      rw [←congrArg Prod.fst he]
      exact hzG
  let D₁ (z : ℂ) := (z*(1-z)) • (G z).1-F j z-∑ i,Φ z i • F i (1-z)
  have hForceA : AnalyticOnNhd ℂ D₁ (ball s₀ r) := by
    intro z hz
    have hEa : AnalyticAt ℂ (fun w : ℂ => w*(1-w)) z :=
      analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
    exact ((hEa.smul (analyticAt_fst.comp (hGA z hz))).sub (hForce j z).1).sub
      (Finset.analyticAt_fun_sum Finset.univ fun i _ => (hΦA i z hz).smul
        (((hForce i (1-z)).1).comp (analyticAt_const.sub analyticAt_id)))
  have hDoff (z : ℂ) (hz : z∈ball s₀ r) (hne : z≠s₀) : (G z).2=D₁ z := by
    obtain ⟨_,he⟩ := (hBall z hz).2.1 hne
    have hPj : Pj z=G z := congrArg Prod.fst he
    have hβj (i : Fin C.count) : β z i=Φ z i :=
      (congrFun (congrArg Prod.snd he) i).trans (hΦEq z hz i).symm
    simpa only [D₁,←hPj,←hβj] using hEq z j
  have hDexact (z : ℂ) (hz : z∈ball s₀ r) : (G z).2=D₁ z := by
    by_cases hn : z=s₀
    · subst z
      have hNear : (fun w => (G w).2)=ᶠ[𝓝[≠] s₀] D₁ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hsB),self_mem_nhdsWithin] with w hw hne
        exact hDoff w hw hne
      exact tendsto_nhds_unique ((analyticAt_snd.comp hG₀).continuousAt.continuousWithinAt.congr' hNear)
        (hForceA s₀ hsB).continuousAt.continuousWithinAt
    · exact hDoff z hz hn
  have hPoint (z : ℂ) (hz : z∈ball s₀ r) (p : Q) : E j z p=
      ℓ p (G z)+originalIncomingCuspWave Γ C j z T p+
        ∑ i,(W z).2 i*originalIncomingCuspWave Γ C i (1-z) T p := by
    let H (w : ℂ) := ℓ p (G w)+originalIncomingCuspWave Γ C j w T p+
      ∑ i,(W w).2 i*originalIncomingCuspWave Γ C i (1-w) T p
    have hCoef (i : Fin C.count) : AnalyticAt ℂ (fun w => (W w).2 i) z :=
      ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin C.count => ℂ) i).analyticAt _).comp
        (analyticAt_snd.comp (hWA z hz))
    have hHA : AnalyticAt ℂ H z := (((ℓ p).analyticAt (G z)).comp (hGA z hz)).add
      (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p z) |>.add
      (Finset.analyticAt_fun_sum Finset.univ fun i _ => (hCoef i).mul
        ((original_incoming_cusp_wave_analyticAt Γ C i (hT i) p (1-z)).comp
          (analyticAt_const.sub analyticAt_id)))
    have hNear : ∀ᶠ w in 𝓝[≠] z, w∈ball s₀ r ∧ w≠s₀ := by
      have hN : ∀ᶠ w in 𝓝[≠] z, w∈ball s₀ r :=
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
      by_cases hn : z=s₀
      · subst z
        exact hN.and self_mem_nhdsWithin
      · exact hN.and (nhdsWithin_le_nhds ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hn))
    have hEq : H=ᶠ[𝓝[≠] z] (fun w => E j w p) := by
      filter_upwards [hNear,hℓg p z] with w hw he
      obtain ⟨_,hEq⟩ := (hBall w hw.1).2.1 hw.2
      simpa only [H,G,←hEq] using he
    exact ((hHA.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hE.2.1 j p (mem_univ z))).mp hEq).eq_of_nhds.symm
  have hU (z : ℂ) : ∃ u : Q→ℂ, z∈ball s₀ r → Continuous u ∧ u=ᵐ[μ] ((G z).1:Q→ℂ) := by
    by_cases hz : z∈ball s₀ r
    · obtain ⟨u,hu,hU⟩ := actual_graph_pair_has_continuous_representative Γ hG (G z) (hGB z hz)
      exact ⟨u,fun _ => ⟨hu,hU⟩⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose U hU using hU
  refine ⟨r,G,F,U,hr,hGA,hForce,hΦA,fun s hs =>
    ⟨hGB s hs,hDexact s hs,(hU s hs).1,(hU s hs).2,?_,?_⟩⟩
  · intro p
    rw [hPoint s hs p,hℓ p (G s) (hGB s hs) (U s) (hU s hs).1 (hU s hs).2]
    simp only [←hΦEq s hs,Φ]
  · intro i y hy
    have hMean := original_eisenstein_band_mean_on_germ_ball Γ C hG hArea hE j
      hT hYT hY hDeep β (fun i => hB i j) Pj (hPM j) hGj (fun s => hZero s j)
      (hRight j) W hr hWA hWg s hs (hGB s hs) (U s) (hU s hs).1 (hU s hs).2 i y hy
    simpa only [←hΦEq s hs] using hMean

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
