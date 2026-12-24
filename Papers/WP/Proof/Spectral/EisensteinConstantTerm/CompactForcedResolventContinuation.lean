import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventForm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicOutgoingGraph

/-! Meromorphic continuation, on the original compact source and quotient,
of the actual nonreal resolvent near both sides of the critical line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators InnerProductSpace Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.FunnelModes ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

/-- The original compact-source resolvent has a meromorphic outgoing
remainder whose graph equation and right-side identification both hold
around every point in the same spectral parameter plane. -/
theorem exists_meromorphic_original_compact_forced_resolvent_remainder
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint Y hY (r,t)))=0) :
    let A := laplacian Γ hG
    let U (s : ℂ) := partialResolvent A (s*(1-s)) (hg.2.toLp g)
    ∃ (β : ℂ → Fin C.count → ℂ) (W : ℂ → originalZeroMeanAtlasForm Γ C hArea Y hDeep)
      (F : Fin C.count → ℂ → V),
      (∀ i, Meromorphic (fun s => β s i)) ∧ Meromorphic W ∧
      (∀ i s, AnalyticAt ℂ (F i) s ∧
        (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T) ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀,
        (J (W s : D),(s*(1-s)) • J (W s : D) + hg.2.toLp g-∑ i,β s i • F i (1-s)) ∈ A.graph) ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
        ((J (W s : D) : V) : Q→ℂ) =ᵐ[μ]
          ((U s : Q→ℂ)-∑ i,β s i • originalIncomingCuspWave Γ C i (1-s) T)) := by
  classical
  dsimp only
  have hForce (i : Fin C.count) := exists_entire_actual_cusp_force Γ C i hArea (hT i)
  choose F hFA hF using hForce
  let F₀ : ℂ → V := fun _ => -(hg.2.toLp g)
  let U (s : ℂ) := partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g)
  let k (s : ℂ) (B : Fin C.count → ℂ) :=
    (U s : Q→ℂ)-∑ i,B i • originalIncomingCuspWave Γ C i (1-s) T
  obtain ⟨β,W,hβ,hW,hGraph,hU⟩ := exists_meromorphic_original_outgoing_graph_remainder Γ C
    hG hArea hT hYT hY hDeep F hFA hF F₀ (fun _ => analyticAt_const) k
    (fun s hs hIm => original_compact_forced_right_complete_form Γ C hG hArea g hg s hs hIm
      hT hYT hY hDeep hOut (fun i => F i (1-s)) (fun i => hF i (1-s)))
  refine ⟨β,W,F,hβ,hW,fun i s => ⟨hFA i s,hF i s⟩,?_ ,hU⟩
  intro s₀
  filter_upwards [hGraph s₀] with s h
  have he : (s*(1-s)) • J (W s : D)-(F₀ s+∑ i,β s i • F i (1-s)) =
      (s*(1-s)) • J (W s : D)+hg.2.toLp g-∑ i,β s i • F i (1-s) := by
    unfold F₀
    abel
  rwa [he] at h

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
