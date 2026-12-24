import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalProjection
open Set MeasureTheory Filter
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

theorem compactCore_pair_in_actual_graph (p : ActualPDE.L2Space Γ × ActualPDE.L2Space Γ)
    (hp : p ∈ ActualOperator.compactCoreGraph Γ) :
    p ∈ (ActualOperator.laplacian Γ hG).graph := by
  rw [ActualOperator.laplacian_graph]
  exact (ActualOperator.compactCoreGraph Γ).le_topologicalClosure hp

section Generic
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalized graph-core approximation, proved by the actual topology and
complex scaling. This lemma asserts no spectral theorem or representative. -/
theorem graph_core_observation_approximation (K : Submodule ℂ (H × H))
    (β : ℝ) (u h : H) (hx : (u,(β : ℂ) • u) ∈ K.topologicalClosure)
    (hobs : inner ℂ h u ≠ 0) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ p : H × H, p ∈ K ∧ inner ℂ h p.1 = 1 ∧ ‖p.2-(β : ℂ) • p.1‖ < ζ := by
  let x : H × H := (u,(β : ℂ) • u)
  let θ : (H × H) → ℂ := fun p => inner ℂ h p.1
  let F : (H × H) → H :=
    fun p => (θ p)⁻¹ • (p.2 - (β : ℂ) • p.1)
  have hθ : ContinuousAt θ x := ((innerSL ℂ h).cont.comp continuous_fst).continuousAt
  have hθx : θ x ≠ 0 := hobs
  have hF : ContinuousAt F x :=
    (hθ.inv₀ hθx).smul
      ((continuous_snd.sub (continuous_const.smul continuous_fst)).continuousAt)
  have hFx : F x = 0 := by simp [F,x]
  have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hne : ∀ᶠ p in 𝓝 x, θ p ≠ 0 := hθ.eventually (hopen.mem_nhds hθx)
  have hsmall : ∀ᶠ p in 𝓝 x, ‖F p‖ < ζ :=
    hF.norm.eventually (isOpen_Iio.mem_nhds
      (by change ‖F x‖ < ζ; rw [hFx,norm_zero]; exact hζ))
  have hxg : x ∈ closure (K : Set (H × H)) := hx
  obtain ⟨q,hq,hqne,hqsmall⟩ :=
    ((mem_closure_iff_frequently.mp hxg).and_eventually (hne.and hsmall)).exists
  let c : ℂ := (θ q)⁻¹
  refine ⟨c • q,K.smul_mem c hq,?_,?_⟩
  · change inner ℂ h (c • q.1) = 1
    rw [inner_smul_right]
    exact inv_mul_cancel₀ hqne
  · change ‖c • q.2 - (β : ℂ) • (c • q.1)‖ < ζ
    have he : c • q.2 - (β : ℂ) • (c • q.1) = F q := by
      change c • q.2 - (β : ℂ) • (c • q.1) = c • (q.2-(β : ℂ) • q.1)
      exact (congrArg (fun z => c • q.2-z) (smul_comm (β : ℂ) c q.1)).trans
        (smul_sub c q.2 ((β : ℂ) • q.1)).symm
    rw [he]
    exact hqsmall

end Generic

/-- SAME actual closed-operator pointwise approximation. The core is the
literal finite span of actual compact smooth pairs; no single smooth
representative or uniform model support radius is asserted here. -/
theorem actual_compactCore_observation_approximation
    (β : ℝ) (u h : ActualPDE.L2Space Γ)
    (hu : u ∈ eigenspace (ActualOperator.laplacian Γ hG) β)
    (hobs : inner ℂ h u ≠ 0) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ p : ActualPDE.L2Space Γ × ActualPDE.L2Space Γ,
      p ∈ ActualOperator.compactCoreGraph Γ ∧ inner ℂ h p.1 = 1 ∧
        ‖p.2-(β : ℂ) • p.1‖ < ζ := by
  apply graph_core_observation_approximation (ActualOperator.compactCoreGraph Γ)
    β u h ?_ hobs ζ hζ
  obtain ⟨hud,hAu⟩ := (mem_eigenspace_iff (ActualOperator.laplacian Γ hG) β u).mp hu
  have hx := (ActualOperator.laplacian Γ hG).mem_graph ⟨u,hud⟩
  rw [hAu,ActualOperator.laplacian_graph] at hx
  exact hx

/-- The approximate state's second core component is the ACTUAL Laplacian
value on its actual domain, rather than an arbitrary error label. -/
theorem actual_compactCore_operator_approximation
    (β : ℝ) (u h : ActualPDE.L2Space Γ)
    (hu : u ∈ eigenspace (ActualOperator.laplacian Γ hG) β)
    (hobs : inner ℂ h u ≠ 0) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ f : ActualPDE.L2Space Γ, inner ℂ h f = 1 ∧
      ∃ hf : f ∈ (ActualOperator.laplacian Γ hG).domain,
        (f,ActualOperator.laplacian Γ hG ⟨f,hf⟩) ∈ ActualOperator.compactCoreGraph Γ ∧
          ‖ActualOperator.laplacian Γ hG ⟨f,hf⟩-(β : ℂ) • f‖ < ζ := by
  obtain ⟨p,hp,ho,he⟩ := actual_compactCore_observation_approximation Γ hG β u h hu hobs ζ hζ
  obtain ⟨w,hw,hAw⟩ := (LinearPMap.mem_graph_iff (ActualOperator.laplacian Γ hG)).mp
    (compactCore_pair_in_actual_graph Γ hG p hp)
  have hd : p.1 ∈ (ActualOperator.laplacian Γ hG).domain := hw ▸ w.property
  have hwe : w = ⟨p.1,hd⟩ := Subtype.ext hw
  have ha : ActualOperator.laplacian Γ hG ⟨p.1,hd⟩ = p.2 := by simpa only [hwe] using hAw
  refine ⟨p.1,ho,hd,?_,?_⟩
  · simpa only [ha] using hp
  · simpa only [ha] using he

end WP.V5.Stage1.CriticalProjection
