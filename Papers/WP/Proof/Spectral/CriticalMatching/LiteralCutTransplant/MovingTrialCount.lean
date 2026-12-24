import Papers.WP.Proof.Spectral.FixedEnergy.DisjointTrialCount
import Papers.WP.Proof.Spectral.Funnel.Energy.ConstantProjection

/-! Deterministic no-loss min–max for the moving cutoffs: center their
whole span on the actual quotient and control the loss in squared norm. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Finset MeasureTheory Filter
open WP.V5.Stage1.FixedEnergy WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelModes
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

private theorem inner_eq_zero_of_ae_disjoint {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q : Lp ℂ 2 μ) (V W : Set Ω) (h : Disjoint V W)
    (hp : ∀ᵐ x ∂μ, x ∉ V → p x = 0) (hq : ∀ᵐ x ∂μ, x ∉ W → q x = 0) :
    inner ℂ p q = 0 := by
  rw [L2.inner_def]
  have hz : (fun x => inner ℂ (p x) (q x)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hp, hq] with x hp hq
    by_cases hx : x ∈ V
    · rw [hq (fun hw => Set.disjoint_left.mp h hx hw), inner_zero_right]
    · rw [hp hx, inner_zero_left]
  rw [integral_congr_ae hz, integral_zero]

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]

/-- The original positive spectral count retains every disjoint trial.
`t'` is the Rayleigh ceiling before projection, and the real area of `S`
controls the loss in norm when projecting off the ambient constant. -/
theorem disjoint_centered_actual_trial_count {k : ℕ}
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (t t' : ℝ) (ht : 0 < t) (ht4 : t < 1/4)
    (S : Set (ActualPDE.Surface Δ)) (hS : MeasurableSet S)
    (hArea : 0 < (ActualPDE.surfaceArea Δ).real univ)
    (hSmall : Real.sqrt ((ActualPDE.surfaceArea Δ).real S /
      (ActualPDE.surfaceArea Δ).real univ) < 1)
    (hGap : t' ≤ t * (1 - Real.sqrt ((ActualPDE.surfaceArea Δ).real S /
      (ActualPDE.surfaceArea Δ).real univ))^2)
    (p q : Fin k → ActualOperator.H Δ)
    (hGraph : ∀ i, (p i,q i) ∈ ActualOperator.closedDifferentialGraph Δ)
    (hNonzero : ∀ i, p i ≠ 0)
    (hRayleigh : ∀ i, (inner ℂ (p i) (q i)).re ≤ t' * ‖p i‖^2)
    (V : Fin k → Set (ActualPDE.Surface Δ)) (hDis : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hp : ∀ i, ∀ᵐ x ∂ActualPDE.surfaceArea Δ, x ∉ V i → p i x = 0)
    (hq : ∀ i, ∀ᵐ x ∂ActualPDE.surfaceArea Δ, x ∉ V i → q i x = 0)
    (hSupport : ∀ i, ∀ᵐ x ∂ActualPDE.surfaceArea Δ, x ∉ S → p i x = 0) :
    (k : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Δ hG) (Ioc 0 t) := by
  classical
  let μ := ActualPDE.surfaceArea Δ
  let α := Real.sqrt (μ.real S / μ.real univ)
  let A := ActualOperator.laplacian Δ hG
  let c₀ := ActualOperator.oneL2 Δ
  let T := Fintype.linearCombination ℂ p
  let D := Fintype.linearCombination ℂ q
  let φ : (Fin k → ℂ) →ₗ[ℂ] ℂ := ((‖c₀‖ : ℂ)^2)⁻¹ • (innerₛₗ ℂ c₀).comp T
  let J := T - φ.smulRight c₀
  have hJ (c : Fin k → ℂ) : J c = T c - (inner ℂ c₀ (T c) / (‖c₀‖ : ℂ)^2) • c₀ := by
    simp [J, φ, div_eq_mul_inv, mul_comm]
  have hpp (i j : Fin k) (hij : i ≠ j) : inner ℂ (p i) (p j) = 0 :=
    inner_eq_zero_of_ae_disjoint μ (p i) (p j) (V i) (V j) (hDis hij) (hp i) (hp j)
  have hpq (i j : Fin k) (hij : i ≠ j) : inner ℂ (p i) (q j) = 0 :=
    inner_eq_zero_of_ae_disjoint μ (p i) (q j) (V i) (V j) (hDis hij) (hp i) (hq j)
  have hT (c : Fin k → ℂ) : ‖T c‖^2 = ∑ i, ‖c i‖^2 * ‖p i‖^2 := by
    rw [show ‖T c‖^2 = (inner ℂ (T c) (T c)).re from
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, show T c = ∑ i, c i • p i from
      Fintype.linearCombination_apply ℂ p c, diagonal_inner_sum p p c hpp]
    apply sum_congr rfl
    intro i _
    rw [show (inner ℂ (p i) (p i)).re = ‖p i‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  have hTD (c : Fin k → ℂ) : (T c, D c) ∈ ActualOperator.closedDifferentialGraph Δ := by
    simp only [T,D,Fintype.linearCombination_apply]
    let pairs (i : Fin k) := c i • (p i,q i)
    have hsum := Submodule.sum_mem (ActualOperator.closedDifferentialGraph Δ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => Submodule.smul_mem _ (c i) (hGraph i))
    have hP : (∑ i, pairs i).1 = ∑ i, c i • p i := by rw [Prod.fst_sum]; rfl
    have hQ : (∑ i, pairs i).2 = ∑ i, c i • q i := by rw [Prod.snd_sum]; rfl
    rw [← hP, ← hQ, Prod.mk.eta]
    exact hsum
  have hTS (c : Fin k → ℂ) : ∀ᵐ x ∂μ, x ∉ S → T c x = 0 := by
    rw [show T c = ∑ i, c i • p i from Fintype.linearCombination_apply ℂ p c]
    have hscalar : ∀ i : Fin k, ⇑(c i • p i) =ᵐ[μ] fun x => c i • p i x := fun i => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • p i),
      ae_all_iff.mpr hscalar, ae_all_iff.mpr hSupport] with x hx hScalar hSupport hNot
    rw [hx, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [hScalar i, hSupport i hNot, smul_zero]
  have hCentered (c : Fin k → ℂ) : J c ∈ ActualOperator.meanZero Δ ∧
      (J c,D c) ∈ ActualOperator.closedDifferentialGraph Δ ∧ ‖J c - T c‖ ≤ α * ‖T c‖ := by
    rw [hJ]
    obtain ⟨hz,hg,hn,_⟩ := actual_explicit_centered_graph_pair_error Δ hG (T c) (D c)
      (hTD c) S hS (hTS c) hArea 0
    exact ⟨hz,hg,hn⟩
  have hMass (c : Fin k → ℂ) : (1-α) * ‖T c‖ ≤ ‖J c‖ := by
    have h := (norm_sub_le (J c) (J c-T c)).trans
      (add_le_add_right (hCentered c).2.2 _)
    rw [sub_sub_cancel] at h
    linarith
  have hInj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h := hMass c
    rw [hc, norm_zero] at h
    have hTc : ‖T c‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h (sub_pos.mpr hSmall))
      (norm_nonneg _)
    have hsum := hT c
    rw [hTc, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsum
    funext i
    have hle : ‖c i‖^2 * ‖p i‖^2 ≤ ∑ j : Fin k, ‖c j‖^2 * ‖p j‖^2 :=
      single_le_sum (f := fun j => ‖c j‖^2 * ‖p j‖^2) (fun _ _ => by positivity) (Finset.mem_univ i)
    rw [← hsum] at hle
    have hpnorm : 0 < ‖p i‖^2 := pow_pos (norm_pos_iff.mpr (hNonzero i)) _
    exact norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_left hle hpnorm, norm_nonneg (c i)])
  let L := LinearMap.range J
  let _ : FiniteDimensional ℂ L := LinearMap.finiteDimensional_range J
  have hL : L ≤ A.kerᗮ := by
    have hker : eigenspace A 0 = A.ker := by simp [eigenspace, LinearPMap.ker]
    rw [← hker, ActualOperator.zero_eigenspace_eq_constants Δ hG]
    rintro _ ⟨c,rfl⟩
    exact (hCentered c).1
  have hC0 : (c₀,0) ∈ A.graph := by
    rw [ActualOperator.laplacian_graph]
    have h := actual_laplacian_graph_of_eigenvector Δ hG 0 c₀ (by
      rw [ActualOperator.zero_eigenspace_eq_constants Δ hG]
      exact Submodule.subset_span (Set.mem_singleton _))
    simpa only [zero_smul] using h
  obtain ⟨a₀,ha₀,hAa₀⟩ := (LinearPMap.mem_graph_iff A).mp hC0
  have hA := ActualOperator.laplacian_selfAdjoint Δ hG
  have hform : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hEnergy (x : ActualOperator.H Δ) (hx : x ∈ L) :
      WP.V5.DenseSpectral.ActualDualEnergy.energy Δ hG x ≤ ENNReal.ofReal (t * ‖x‖^2) := by
    obtain ⟨c,rfl⟩ := hx
    have hGJ : (J c, D c) ∈ A.graph := by
      rw [ActualOperator.laplacian_graph]
      exact (hCentered c).2.1
    obtain ⟨y,hy,hAy⟩ := (LinearPMap.mem_graph_iff A).mp hGJ
    change (y : ActualOperator.H Δ) = J c at hy
    change A y = D c at hAy
    have hOrth : inner ℂ c₀ (D c) = 0 := by
      have h := hform a₀ y
      rw [ha₀, hAa₀, hAy, inner_zero_left] at h
      exact h.symm
    have hinner : inner ℂ (J c) (D c) = inner ℂ (T c) (D c) := by
      rw [hJ, inner_sub_left, inner_smul_left, hOrth, mul_zero, sub_zero]
    calc
      WP.V5.DenseSpectral.ActualDualEnergy.energy Δ hG (J c) =
          ENNReal.ofReal ((inner ℂ (J c) (D c)).re) := by
        rw [← hy, domain_energy_eq Δ hG y, hAy]
      _ = ENNReal.ofReal ((inner ℂ (T c) (D c)).re) := by rw [hinner]
      _ ≤ ENNReal.ofReal (t' * ‖T c‖^2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [show T c = ∑ i, c i • p i from Fintype.linearCombination_apply ℂ p c,
          show D c = ∑ i, c i • q i from Fintype.linearCombination_apply ℂ q c,
          diagonal_inner_sum p q c hpq,
          show ‖∑ i, c i • p i‖^2 = ∑ i, ‖c i‖^2 * ‖p i‖^2 from hT c, mul_sum]
        apply sum_le_sum
        intro i _
        calc
          _ ≤ ‖c i‖^2 * (t' * ‖p i‖^2) := mul_le_mul_of_nonneg_left (hRayleigh i) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ ENNReal.ofReal (t * ‖J c‖^2) := by
        apply ENNReal.ofReal_le_ofReal
        have hSquared := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hSmall.le) (norm_nonneg _))
          (hMass c) 2
        rw [mul_pow] at hSquared
        calc
          t' * ‖T c‖^2 ≤ (t * (1-α)^2) * ‖T c‖^2 := mul_le_mul_of_nonneg_right hGap (sq_nonneg _)
          _ = t * ((1-α)^2 * ‖T c‖^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hSquared ht.le
  have hess := (ActualOperator.finite_area_noncompact_spectrum Δ hG hnc).2.1
  have hgap : essentialRealSpectrum A ∩ Iio (1/4) = ∅ := by rw [hess, Set.Ici_inter_Iio, Set.Ico_self]
  have hout := WP.V5.Stage1.FermiCollar.ApprovedClassical.actual_complete_form_minmax Δ hG
    hA (ActualOperator.laplacian_nonnegative Δ hG) (1/4) (by norm_num) hgap L inferInstance hL t ht ht4 hEnergy
  rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hout
  exact hout

end WP.V5.Stage1.LiteralCutTransplant
