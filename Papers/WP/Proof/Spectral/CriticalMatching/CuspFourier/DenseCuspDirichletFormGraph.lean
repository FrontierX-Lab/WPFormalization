import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletFormSpace

/-! The mass projection of the actual closed Dirichlet form is injective.
The ambient dual energy proves closability in the same physical norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic WP.V5.DenseSpectral.ActualDualEnergy

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A sequence of actual smooth tests converges in both components to
each point of the closed graph. -/
theorem exists_smoothCoreFormGraph_seq (M : Set (ActualPDE.Surface Γ))
    (u : closedCoreFormGraph M) :
    ∃ p : ℕ → CoreFormAmbient M, (∀ n, p n ∈ smoothCoreFormGraph M) ∧
      Tendsto p atTop (𝓝 (u : CoreFormAmbient M)) :=
  mem_closure_iff_seq_limit.mp u.property

private theorem norm_sq_Cauchy_of_tendsto {E : Type} [NormedAddCommGroup E]
    {v : ℕ → E} {vLim : E} (h : Tendsto v atTop (𝓝 vLim)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      ENNReal.ofReal (‖v n - v m‖ ^ 2) ≤ ε := by
  intro ε hε
  obtain ⟨δ,hδ₀,hδε⟩ := exists_between hε
  have hδfin := (hδε.trans_le le_top).ne
  have hδpos := ENNReal.toReal_pos hδ₀.ne' hδfin
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (√δ.toReal) (Real.sqrt_pos.2 hδpos)
  refine ⟨N,fun n m hn hm => ?_⟩
  have hlt := hN n hn m hm
  rw [dist_eq_norm] at hlt
  have hsq : ‖v n - v m‖ ^ 2 ≤ δ.toReal := by
    have hroot := Real.sq_sqrt hδpos.le
    nlinarith [norm_nonneg (v n-v m), sq_nonneg (‖v n-v m‖ - √δ.toReal)]
  exact (ENNReal.ofReal_le_ofReal hsq).trans ((ENNReal.ofReal_toReal hδfin).trans_le hδε.le)

private theorem coreFormMass_zero_snd (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : closedCoreFormGraph M) (hu : coreFormProjection M u = 0) :
    (u : CoreFormAmbient M).snd = 0 := by
  obtain ⟨p,hp,hLim⟩ := exists_smoothCoreFormGraph_seq M u
  let v (n : ℕ) := coreZeroExtension M (p n).fst
  have hV : Tendsto v atTop (𝓝 0) := by
    have h := ((coreZeroExtension M).isometry.continuous.comp
      (WithLp.continuous_fst 2 (CoreL2 M) (CoreGradientL2 Γ))).tendsto (u : CoreFormAmbient M) |>.comp hLim
    change Tendsto v atTop (𝓝 (coreZeroExtension M (coreFormProjection M u))) at h
    simpa only [hu, map_zero] using h
  have hS : Tendsto (fun n => (p n).snd) atTop (𝓝 (u : CoreFormAmbient M).snd) :=
    (WithLp.continuous_snd 2 (CoreL2 M) (CoreGradientL2 Γ)).tendsto _ |>.comp hLim
  have hEq (n m : ℕ) : energy Γ hG (v n - v m) = ENNReal.ofReal (‖(p n).snd - (p m).snd‖^2) := by
    simpa only [v, WithLp.sub_fst, WithLp.sub_snd, map_sub] using
      smoothCoreFormGraph_dual_energy M hG ((smoothCoreFormGraph M).sub_mem (hp n) (hp m))
  have hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m → energy Γ hG (v n - v m) ≤ ε := by
    simpa only [hEq] using norm_sq_Cauchy_of_tendsto hS
  have h0 := original_dual_energy_tendsto_of_form_cauchy hG v 0 hV hC
  have hNeg (n : ℕ) : energy Γ hG (0-v n) = ENNReal.ofReal (‖(p n).snd‖^2) := by
    simpa only [v, zero_sub, WithLp.neg_fst, WithLp.neg_snd, map_neg, norm_neg] using
      smoothCoreFormGraph_dual_energy M hG ((smoothCoreFormGraph M).neg_mem (hp n))
  simp only [hNeg] at h0
  have hQ := ENNReal.tendsto_ofReal (hS.norm.pow 2)
  have hE := tendsto_nhds_unique hQ h0
  apply norm_eq_zero.mp
  have hE' := ENNReal.ofReal_eq_zero.mp hE
  nlinarith [norm_nonneg ((u : CoreFormAmbient M).snd)]

/-- The original closed weak form is the graph of a single gradient on
the actual core L², with no additional boundary regularity input. -/
theorem coreFormProjection_injective (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    Function.Injective (coreFormProjection M) := by
  intro u v huv
  have h0 : coreFormProjection M (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hS := coreFormMass_zero_snd M hG (u-v) h0
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact huv
  · exact sub_eq_zero.mp hS

end WP.V5.Stage1.DenseCuspZero
