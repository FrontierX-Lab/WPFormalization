import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventNormalizedCoefficient
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactEisensteinPairing
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringReality
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightMeromorphicGerm

/-! The original compact-source outgoing coefficient has the same
regular critical germ as the literal compact Eisenstein transform. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The normalized outgoing coefficient of the original continued resolvent
is the literal Eisenstein pairing divided by `2s-1` on its critical germ. -/
theorem original_compact_outgoing_critical_coefficient_germ
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    {T₀ T Y : ℝ} (hY₀ : 0<T₀) (hT₀ : ∀ i, C.height i≤T₀) (hT : T₀<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint T₀ hY₀ (r,t)))=0)
    (hCut : ∀ i p, g p=0 ∨ ∀ s, originalIncomingCuspWave Γ C i s T p=0)
    (β : ℂ → Fin C.count → ℂ) (w : ℂ → V)
    (hMer : ∀ i, Meromorphic (fun s => β s i))
    (hZero : ∀ s, w s ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (s₀ : ℂ) (hs₀ : s₀.re=1/2) (hIm₀ : s₀.im≠0)
    (hRep : ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      (w s : Q→ℂ) =ᵐ[μ]
        ((partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g) : Q→ℂ)-
          ∑ i,β s i • originalIncomingCuspWave Γ C i (1-s) T)) :
    ∀ i : Fin C.count,
      let b (s : ℂ) := (∫ p,g p*E i s p ∂μ)/(2*s-1)
      AnalyticAt ℂ b s₀ ∧ (fun s => β s i) =ᶠ[𝓝[≠] s₀] b := by
  intro i
  dsimp only
  have hT' (j : Fin C.count) : C.height j<T := (hT₀ j).trans_lt hT
  let f (p : Q) := conj (g p)
  have hf : MemLp f 2 μ := by
    apply hg.2.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hg.2.aestronglyMeasurable)
    exact ae_of_all _ (fun _ => by simp)
  have hfCut (j : Fin C.count) (s : ℂ) (p : Q) :
      conj (f p)*originalIncomingCuspWave Γ C j s T p=0 := by
    rcases hCut j p with h | h
    · simp [f,h]
    · rw [h s,mul_zero]
  have hNum : AnalyticAt ℂ (fun s => ∫ p,g p*E i s p ∂μ) s₀ := by
    simpa only [f,Complex.conj_conj] using (actual_eisenstein_compact_pairing_analyticAt_critical
      Γ C hG hArea E hE i hT' hYT hY hDeep f hf hfCut s₀ hs₀).1
  have hDen₀ : 2*s₀-1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.sub_im,Complex.mul_im] at hi
    exact hIm₀ (by linarith)
  let b (s : ℂ) := (∫ p,g p*E i s p ∂μ)/(2*s-1)
  have hb : AnalyticAt ℂ b s₀ := hNum.div ((analyticAt_const.mul analyticAt_id).sub analyticAt_const) hDen₀
  refine ⟨hb,meromorphic_right_germ_unique hs₀ hIm₀ _ _ (hMer i s₀) hb.meromorphicAt ?_⟩
  filter_upwards [hRep] with s hProp hs hI
  have hGcut (j : Fin C.count) (p : Q) :
      conj (originalIncomingCuspWave Γ C j (conj s) T p)*g p=0 := by
    rcases hCut j p with h | h
    · rw [h,mul_zero]
    · rw [h (conj s),map_zero,zero_mul]
  have hCoeff := original_compact_resolvent_normalized_outgoing_coefficient Γ C hG hArea E hE g hg
    s hs hI hY₀ hT₀ hT hYT hY hDeep hOut hGcut (β s) (w s) (hZero s) (hProp hs hI) i
  have hInt : (∫ p,conj (E i (conj s) p)*g p ∂μ)=(∫ p,g p*E i s p ∂μ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change conj (E i (conj s) p)*g p = g p*E i s p
      rw [original_eisenstein_nonreal_right_conj Γ C i hG E hE hArea s hs hI p,mul_comm]
  have hDen : 2*s-1≠0 := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num [Complex.sub_re,Complex.mul_re] at hRe
    linarith
  change β s i=(∫ p,g p*E i s p ∂μ)/(2*s-1)
  rw [←hInt,←hCoeff,mul_comm, mul_div_cancel_right₀ _ hDen]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
