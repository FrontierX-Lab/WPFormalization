import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventCriticalCoefficient
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventReflectedReadout
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalScatteringReflection

/-! The exact boundary jump of the original resolvent on compactly
supported data is the full positive original Eisenstein spectral sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.FunnelModes WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ

theorem compact_probe_outgoing_cutoff_pair_eq
    (f : Q→ℂ) (hf : MemLp f 2 μ) (u v : V) (β : Fin C.count → ℂ) (s : ℂ) (T : ℝ)
    (hCut : ∀ i p, conj (f p)*originalIncomingCuspWave Γ C i s T p=0)
    (hAe : (u : Q→ℂ)=ᵐ[μ]
      ((v : Q→ℂ)-∑ i,β i • originalIncomingCuspWave Γ C i s T)) :
    ⟪hf.toLp f,u⟫_ℂ=⟪hf.toLp f,v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hAe] with p hfP hp
  rw [RCLike.inner_apply,RCLike.inner_apply,hfP,hp]
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sub_mul,Finset.sum_mul]
  have h (i : Fin C.count) : β i*originalIncomingCuspWave Γ C i s T p*conj (f p)=0 := by
    rw [mul_assoc,mul_comm (originalIncomingCuspWave Γ C i s T p),hCut i p,mul_zero]
  simp only [h,Finset.sum_const_zero,sub_zero]

/-- At a regular critical parameter the jump of the literal continued
compact-source resolvent is the normalized sum of its actual Eisenstein
coefficients, with the sign given by the `A-z` resolvent. -/
theorem original_compact_resolvent_critical_jump_of_regular_germs
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    {T₀ T Y : ℝ} (hY₀ : 0<T₀) (hT₀ : ∀ i, C.height i≤T₀) (hT : T₀<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint T₀ hY₀ (r,t)))=0)
    (hCut : ∀ i p, g p=0 ∨ ∀ s, originalIncomingCuspWave Γ C i s T p=0)
    (β : ℂ → Fin C.count → ℂ) (W : ℂ → originalZeroMeanAtlasForm Γ C hArea Y hDeep)
    (F : Fin C.count → ℂ → V)
    (hβ : ∀ i, Meromorphic (fun s => β s i))
    (hF : ∀ i s, (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T)
    (hGraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀,
      (J (W s : D),(s*(1-s)) • J (W s : D)+hg.2.toLp g-∑ i,β s i • F i (1-s)) ∈
        (laplacian Γ hG).graph)
    (hRep : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      ((J (W s : D) : V) : Q→ℂ) =ᵐ[μ]
        ((partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g) : Q→ℂ)-
          ∑ i,β s i • originalIncomingCuspWave Γ C i (1-s) T))
    (s₀ : ℂ) (hs₀ : s₀.re=1/2) (hIm : s₀.im≠0)
    (hA₀ : AnalyticAt ℂ W s₀) (hA₁ : AnalyticAt ℂ W (1-s₀)) :
    ⟪hg.2.toLp g,J (W s₀ : D)⟫_ℂ-⟪hg.2.toLp g,J (W (1-s₀) : D)⟫_ℂ =
      (2*s₀-1)⁻¹*∑ i, ((Complex.normSq (∫ p,conj (g p)*E i s₀ p ∂μ)) : ℂ) := by
  classical
  let Z := originalZeroMeanAtlasForm Γ C hArea Y hDeep
  let w (s : ℂ) := J (W s : D)
  let d (s : ℂ) := ⟪hg.2.toLp g,w s⟫_ℂ
  let a (s : ℂ) (i : Fin C.count) := ∫ p,conj (g p)*E i s p ∂μ
  let b (s : ℂ) (i : Fin C.count) := (∫ p,g p*E i s p ∂μ)/(2*s-1)
  have hT' (i : Fin C.count) : C.height i<T := (hT₀ i).trans_lt hT
  have hgCut (i : Fin C.count) (s : ℂ) (p : Q) :
      conj (g p)*originalIncomingCuspWave Γ C i s T p=0 := by
    rcases hCut i p with h | h
    · simp [h]
    · rw [h s,mul_zero]
  have hRefRe : (1-s₀).re=1/2 := by simp [Complex.sub_re,hs₀]; norm_num
  have hRefIm : (1-s₀).im≠0 := by simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero] using hIm
  have hBeta (i : Fin C.count) := original_compact_outgoing_critical_coefficient_germ Γ C
    hG hArea E hE g hg hY₀ hT₀ hT hYT hY hDeep hOut hCut β w hβ
    (fun s => (W s).property) (1-s₀) hRefRe hRefIm (hRep (1-s₀)) i
  have hGraphRef : ∀ᶠ s in 𝓝[≠] s₀,
      (((w (1-s)),((1-s)*(1-(1-s))) • (w (1-s))+hg.2.toLp g-∑ i,β (1-s) i • F i s)) ∈
        (laplacian Γ hG).graph := by
    let e := Homeomorph.subLeft (1:ℂ)
    have h := hGraph (1-s₀)
    rw [←show map e (𝓝[≠] s₀)=𝓝[≠] (1-s₀) from e.map_punctured_nhds_eq s₀,eventually_map] at h
    filter_upwards [h] with s hs
    have he : 1-(1-s)=s := by ring
    simpa only [e,Homeomorph.subLeft_apply,he,w] using hs
  have hBetaRef : ∀ᶠ s in 𝓝[≠] s₀, ∀ i, β (1-s) i=b (1-s) i := by
    let e := Homeomorph.subLeft (1:ℂ)
    apply eventually_all.mpr
    intro i
    have h : ∀ᶠ s in 𝓝[≠] (1-s₀), β s i=b s i := (hBeta i).2
    rw [←show map e (𝓝[≠] s₀)=𝓝[≠] (1-s₀) from e.map_punctured_nhds_eq s₀,eventually_map] at h
    exact h
  have hRight : ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      d s-d (1-s) = -∑ i,b (1-s) i*a s i := by
    filter_upwards [hRep s₀,hGraphRef,hBetaRef] with s hU hG' hB hs hI
    have hOrd := compact_probe_outgoing_cutoff_pair_eq Γ C g hg.2 (w s)
      (partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g)) (β s) (1-s) T
      (fun i p => hgCut i (1-s) p) (hU hs hI)
    have hDiff := original_compact_resolvent_reflected_pairing_readout Γ C hG hArea E hE s hs hI
      (hg.2.toLp g) (w (1-s)) g hg.2 (β (1-s)) (fun i => F i s) hT'
      (fun i => hF i s) (fun i p => hgCut i s p) hG'
    change d s-d (1-s)=_
    rw [show d s=⟪hg.2.toLp g,partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g)⟫_ℂ from hOrd]
    simpa only [hB,a,d] using hDiff
  have hd (s : ℂ) (h : AnalyticAt ℂ W s) : AnalyticAt ℂ d s := by
    let L := (innerSL ℂ (hg.2.toLp g)).comp ((J).comp Z.subtypeL)
    exact (L.analyticAt (W s)).comp h
  have hRef : AnalyticAt ℂ (fun s : ℂ => 1-s) s₀ := analyticAt_const.sub analyticAt_id
  have hLeft := (hd s₀ hA₀).sub ((hd (1-s₀) hA₁).comp hRef)
  have ha (i : Fin C.count) : AnalyticAt ℂ (fun s => a s i) s₀ :=
    (actual_eisenstein_compact_pairing_analyticAt_critical Γ C hG hArea E hE i hT' hYT hY hDeep
      g hg.2 (fun j s p => hgCut j s p) s₀ hs₀).1
  have hSum : AnalyticAt ℂ (fun s => -∑ i,b (1-s) i*a s i) s₀ :=
    ((Finset.analyticAt_fun_sum Finset.univ fun i _ => ((hBeta i).1.comp hRef).mul (ha i))).neg
  have hNear := meromorphic_right_germ_unique hs₀ hIm _ _ hLeft.meromorphicAt hSum.meromorphicAt hRight
  have hAt := ((hLeft.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hSum.meromorphicNFAt).mp hNear).eq_of_nhds
  change d s₀-d (1-s₀)=_
  have hAt' : d s₀-d (1-s₀)= -∑ i,b (1-s₀) i*a s₀ i := hAt
  rw [hAt']
  have hConj : 1-s₀=conj s₀ := by
    apply Complex.ext
    · norm_num [Complex.sub_re,hs₀]
    · simp [Complex.sub_im]
  have hConjA (i : Fin C.count) : (∫ p,g p*E i (1-s₀) p ∂μ)=conj (a s₀ i) := by
    change (∫ p,g p*E i (1-s₀) p ∂μ)=conj (∫ p,conj (g p)*E i s₀ p ∂μ)
    rw [←integral_conj]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    change g p*E i (1-s₀) p = conj (conj (g p)*E i s₀ p)
    rw [map_mul,Complex.conj_conj,hConj]
    congr 1
    have he := original_eisenstein_critical_conj Γ C hG E hE hArea i (conj s₀)
      (by simpa only [Complex.conj_re] using hs₀) p
    simpa only [Complex.conj_conj] using he.symm
  have hTerm (i : Fin C.count) : b (1-s₀) i*a s₀ i =
      -(2*s₀-1)⁻¹*(Complex.normSq (a s₀ i) : ℂ) := by
    change ((∫ p,g p*E i (1-s₀) p ∂μ)/(2*(1-s₀)-1))*a s₀ i = _
    rw [hConjA,show 2*(1-s₀)-1= -(2*s₀-1) by ring,div_eq_mul_inv,inv_neg]
    rw [show conj (a s₀ i) * -(2*s₀-1)⁻¹ * a s₀ i =
      -(2*s₀-1)⁻¹*(a s₀ i * conj (a s₀ i)) by ring,Complex.mul_conj]
  simp only [hTerm,neg_mul,Finset.sum_neg_distrib,neg_neg,Finset.mul_sum,a]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
