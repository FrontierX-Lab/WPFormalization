import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventCriticalJump
import Mathlib.Topology.Compactness.Lindelof

/-! The original scalar compact-source resolvent satisfies the literal
critical Eisenstein jump away from a closed discrete exceptional set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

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
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ

/-- The scalar meromorphic continuation and its exact Eisenstein jump
are both constructed from the original compact-source graph, with the
exceptional parameters forming a closed discrete set. -/
theorem exists_original_compact_scalar_resolvent_jump
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    {T₀ T Y : ℝ} (hY₀ : 0<T₀) (hT₀ : ∀ i, C.height i≤T₀) (hT : T₀<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint T₀ hY₀ (r,t)))=0)
    (hCut : ∀ i p, g p=0 ∨ ∀ s, originalIncomingCuspWave Γ C i s T p=0) :
    let A := laplacian Γ hG
    let v := hg.2.toLp g
    ∃ (F : ℂ→ℂ) (S : Set ℂ), Meromorphic F ∧ IsClosed S ∧ IsDiscrete S ∧ S.Countable ∧
      (∀ s ∉ S, AnalyticAt ℂ F s) ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
        F s=⟪v,partialResolvent A (s*(1-s)) v⟫_ℂ) ∧
      ∀ s : ℂ, s.re=1/2 → s.im≠0 → s∉S → 1-s∉S →
        F s-F (1-s)=(2*s-1)⁻¹*∑ i, ((Complex.normSq (∫ p,conj (g p)*E i s p ∂μ)) : ℂ) := by
  classical
  dsimp only
  have hT' (i : Fin C.count) : C.height i<T := (hT₀ i).trans_lt hT
  have hOutY (i : Fin C.count) (r : ℝ) (hr : 0<r) (t : ℝ) :
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint Y hY (r,t)))=0 := by
    let y := Y*Real.exp r
    have hy : T₀<y := by
      have hLT : T₀<Y := by linarith
      exact hLT.trans_le (le_mul_of_one_le_right hY.le (Real.one_le_exp_iff.mpr hr.le))
    let r₀ := Real.log (y/T₀)
    have hr₀ : 0<r₀ := Real.log_pos ((lt_div_iff₀ hY₀).mpr (by simpa using hy))
    have hYr : T₀*Real.exp r₀=y := by rw [Real.exp_log (div_pos (hY₀.trans hy) hY₀),mul_div_cancel₀ _ hY₀.ne']
    have hPt : logarithmicCuspPoint T₀ hY₀ (r₀,t)=logarithmicCuspPoint Y hY (r,t) := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · exact hYr
    rw [←hPt]
    exact hOut i r₀ hr₀ t
  obtain ⟨β,W,F,hβ,hW,hF,hGerm,hRep⟩ :=
    exists_meromorphic_original_compact_forced_resolvent_remainder Γ C hG hArea g hg
      hT' hYT hY hDeep hOutY
  let Z := originalZeroMeanAtlasForm Γ C hArea Y hDeep
  let w (s : ℂ) := J (W s : D)
  let L := (innerSL ℂ (hg.2.toLp g)).comp ((J).comp Z.subtypeL)
  let d (s : ℂ) := L (W s)
  let S : Set ℂ := {s | ¬AnalyticAt ℂ W s}
  have hS : Sᶜ ∈ Filter.codiscreteWithin (univ : Set ℂ) := by
    filter_upwards [(show MeromorphicOn W univ from fun s _ => hW s).analyticAt_mem_codiscreteWithin]
      with s hs
    exact fun hBad => hBad hs
  have hSD : IsDiscrete S := by simpa only [inter_univ] using isDiscrete_of_codiscreteWithin hS
  have hSO : IsClosed S := by
    have hComp : Sᶜ={s | AnalyticAt ℂ W s} := by
      ext s
      change (¬¬AnalyticAt ℂ W s) ↔ AnalyticAt ℂ W s
      exact not_not
    have hA : IsOpen {s | AnalyticAt ℂ W s} :=
      isOpen_iff_mem_nhds.mpr fun s hs => (show AnalyticAt ℂ W s from hs).eventually_analyticAt
    have hO : IsOpen Sᶜ := hComp.symm ▸ hA
    simpa only [compl_compl] using hO.isClosed_compl
  have hSC : S.Countable := (isLindelof_iff_lindelofSpace.mpr inferInstance : IsLindelof S).countable_of_isDiscrete hSD
  have hdM : Meromorphic d := fun s => meromorphicAt_linear_test L (hW s)
  have hdA (s : ℂ) (hs : s∉S) : AnalyticAt ℂ d s :=
    (L.analyticAt (W s)).comp (not_not.mp hs)
  have hgCut (i : Fin C.count) (s : ℂ) (p : Q) :
      conj (g p)*originalIncomingCuspWave Γ C i s T p=0 := by
    rcases hCut i p with h | h
    · simp [h]
    · rw [h s,mul_zero]
  refine ⟨d,S,hdM,hSO,hSD,hSC,hdA,?_ ,?_⟩
  · intro s₀
    filter_upwards [hRep s₀] with s he hs hI
    exact compact_probe_outgoing_cutoff_pair_eq Γ C g hg.2 (w s)
      (partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g)) (β s) (1-s) T
      (fun i p => hgCut i (1-s) p) (he hs hI)
  · intro s hs hI hS' hS''
    exact original_compact_resolvent_critical_jump_of_regular_germs Γ C hG hArea E hE g hg
      hY₀ hT₀ hT hYT hY hDeep hOut hCut β W F hβ (fun i s => (hF i s).2) hGerm hRep
      s hs hI (not_not.mp hS')
      (not_not.mp hS'')

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
