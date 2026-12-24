import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualGraphMinmaxCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ObservationInjection

/-! The lower count of Appendix V uses a uniform trial accuracy independent
of the number of retained pants. Pairwise disjoint support diagonalizes both
the norm and the form, and intersection with the constant-perpendicular space
costs at most one dimension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.FixedEnergy

open Finset Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

theorem diagonal_inner_sum {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f g : Fin k → E) (a : Fin k → ℂ)
    (hfg : ∀ i j, i ≠ j → inner ℂ (f i) (g j) = 0) :
    (inner ℂ (∑ i, a i • f i) (∑ i, a i • g i)).re =
      ∑ i, ‖a i‖ ^ 2 * (inner ℂ (f i) (g i)).re := by
  classical
  rw [sum_inner, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · intro j _ hij
    simp [inner_smul_left, inner_smul_right, hfg i j (Ne.symm hij)]
  · simp

theorem inner_toLp_eq_zero_of_disjoint {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} (u v : Ω → ℂ) (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) (h : Disjoint (tsupport u) (tsupport v)) :
    inner ℂ (hu.toLp u) (hv.toLp v) = 0 := by
  rw [L2.inner_def]
  have he : (fun x => inner ℂ ((hu.toLp u) x) ((hv.toLp v) x)) =ᵐ[μ]
      (fun _ => 0) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx]
    by_cases hx : x ∈ tsupport u
    · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h.le_bot ⟨hx, hm⟩)
      rw [hv0, inner_zero_right]
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  rw [integral_congr_ae he, integral_zero]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem domain_energy_eq
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : (ActualOperator.laplacian Γ hG).domain) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (u : ActualPDE.L2Space Γ) =
      ENNReal.ofReal ((inner ℂ (u : ActualPDE.L2Space Γ)
        (ActualOperator.laplacian Γ hG u)).re) := by
  let A := ActualOperator.laplacian Γ hG
  have hA := ActualOperator.laplacian_selfAdjoint Γ hG
  have hform : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  unfold WP.V5.DenseSpectral.ActualDualEnergy.energy
  apply le_antisymm
  · refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    have hpos := ActualOperator.laplacian_nonnegative Γ hG (u - v)
    have hs : ⟪(u : ActualPDE.L2Space Γ), A v⟫_ℂ =
        ⟪A u, (v : ActualPDE.L2Space Γ)⟫_ℂ := (hform u v).symm
    have hs' : (inner ℂ (v : ActualPDE.L2Space Γ) (A u)).re =
        (inner ℂ (u : ActualPDE.L2Space Γ) (A v)).re := by
      rw [hs]
      exact (inner_re_symm (𝕜 := ℂ) _ _)
    change 0 ≤ (inner ℂ ((u : ActualPDE.L2Space Γ) - (v : ActualPDE.L2Space Γ))
      (A (u - v))).re at hpos
    rw [LinearPMap.map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, hs'] at hpos
    linarith
  · refine le_iSup_of_le u ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Disjoint actual compact trials with individual Rayleigh quotients at most
`t` give the complete positive spectral count, losing at most the constant.
The error tests are on the same closed Laplacian in which the count is taken. -/
theorem disjoint_actual_trial_count {k : ℕ}
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (t : ℝ) (ht : 0 < t) (ht4 : t < 1 / 4)
    (u v : Fin k → ActualPDE.Surface Γ → ℂ)
    (hu : ∀ i, MemLp (u i) 2 (ActualPDE.surfaceArea Γ))
    (hv : ∀ i, MemLp (v i) 2 (ActualPDE.surfaceArea Γ))
    (hgraph : ∀ i, ((hu i).toLp (u i), (hv i).toLp (v i)) ∈
      (ActualOperator.laplacian Γ hG).graph)
    (htrial : ∀ i, (hu i).toLp (u i) ≠ 0)
    (hRayleigh : ∀ i, (inner ℂ ((hu i).toLp (u i)) ((hv i).toLp (v i))).re ≤
      t * ‖(hu i).toLp (u i)‖ ^ 2)
    (hdis : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))))
    (hCompanion : ∀ i, tsupport (v i) ⊆ tsupport (u i)) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ioc 0 t) := by
  classical
  let A := ActualOperator.laplacian Γ hG
  let f (i : Fin k) := (hu i).toLp (u i)
  let g (i : Fin k) := (hv i).toLp (v i)
  choose a ha hAa using fun i => (LinearPMap.mem_graph_iff A).mp (hgraph i)
  let T := Fintype.linearCombination ℂ f
  have hf (i j : Fin k) (hne : i ≠ j) : inner ℂ (f i) (f j) = 0 :=
    inner_toLp_eq_zero_of_disjoint (u i) (u j) (hu i) (hu j) (hdis hne)
  have hfg (i j : Fin k) (hne : i ≠ j) : inner ℂ (f i) (g j) = 0 :=
    inner_toLp_eq_zero_of_disjoint (u i) (v j) (hu i) (hv j)
      ((hdis hne).mono_right (hCompanion j))
  have hnorm (c : Fin k → ℂ) :
      ‖T c‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖f i‖ ^ 2 := by
    have h := diagonal_inner_sum f f c hf
    have hs (x : ActualPDE.L2Space Γ) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) x
    calc
      _ = (inner ℂ (T c) (T c)).re := (hs _).symm
      _ = ∑ i, ‖c i‖ ^ 2 * (inner ℂ (f i) (f i)).re := by
        rw [show T c = ∑ i, c i • f i from Fintype.linearCombination_apply ℂ f c]
        exact h
      _ = _ := sum_congr rfl (fun i _ => congrArg (fun q : ℝ => ‖c i‖ ^ 2 * q) (hs _))
  have hInj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hsum := hnorm c
    rw [hc, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsum
    funext i
    have hle : ‖c i‖ ^ 2 * ‖f i‖ ^ 2 ≤ ∑ j : Fin k, ‖c j‖ ^ 2 * ‖f j‖ ^ 2 :=
      single_le_sum (f := fun j => ‖c j‖ ^ 2 * ‖f j‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ i)
    rw [← hsum] at hle
    have hp : 0 < ‖f i‖ ^ 2 := by
      exact pow_pos (norm_pos_iff.mpr (htrial i)) _
    have hn := nonpos_of_mul_nonpos_left hle hp
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (c i)])
  let phi : Module.Dual ℂ (Fin k → ℂ) := (innerₛₗ ℂ (ActualOperator.oneL2 Γ)).comp T
  let J := T.comp (LinearMap.ker phi).subtype
  have hJ : Function.Injective J := fun x y hxy => Subtype.ext (hInj hxy)
  let V := LinearMap.range J
  let _ : FiniteDimensional ℂ V := LinearMap.finiteDimensional_range J
  have hV : V ≤ A.kerᗮ := by
    have hzero := ActualOperator.zero_eigenspace_eq_constants Γ hG
    have hker : eigenspace A 0 = A.ker := by simp [eigenspace, LinearPMap.ker]
    rw [← hker, hzero]
    rintro x ⟨c, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr c.property
  have hdim : k - 1 ≤ Module.finrank ℂ V := by
    rw [LinearMap.finrank_range_of_inj hJ]
    have h := LinearMap.finrank_range_add_finrank_ker phi
    have hle := Submodule.finrank_mono (le_top : LinearMap.range phi ≤ ⊤)
    simp only [finrank_top, Module.finrank_self] at hle
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hEnergy (x : ActualPDE.L2Space Γ) (hx : x ∈ V) :
      WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG x ≤ ENNReal.ofReal (t * ‖x‖ ^ 2) := by
    obtain ⟨c, rfl⟩ := hx
    let y : A.domain := ∑ i, c.val i • a i
    have hy : (y : ActualPDE.L2Space Γ) = T c.val := by
      simp only [y, Submodule.coe_sum, Submodule.coe_smul, ha, T, Fintype.linearCombination_apply, f]
    have hAy : A y = ∑ i, c.val i • g i := by
      change A.toFun (∑ i, c.val i • a i) = _
      simp only [map_sum, map_smul]
      apply sum_congr rfl
      intro i _
      exact congrArg (fun x : ActualPDE.L2Space Γ => c.val i • x) (hAa i)
    change WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (T c.val) ≤
      ENNReal.ofReal (t * ‖T c.val‖ ^ 2)
    rw [← hy, domain_energy_eq Γ hG y, hAy, hy, hnorm]
    apply ENNReal.ofReal_le_ofReal
    rw [Fintype.linearCombination_apply, diagonal_inner_sum f g c.val hfg, mul_sum]
    apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (hRayleigh i) (sq_nonneg ‖c.val i‖)).trans_eq (by ring)
  have hess := (ActualOperator.finite_area_noncompact_spectrum Γ hG hnc).2.1
  have hgap : essentialRealSpectrum A ∩ Iio (1 / 4) = ∅ := by
    rw [hess, Set.Ici_inter_Iio, Set.Ico_self]
  have hout := WP.V5.Stage1.FermiCollar.ApprovedClassical.actual_complete_form_minmax Γ hG
    (ActualOperator.laplacian_selfAdjoint Γ hG) (ActualOperator.laplacian_nonnegative Γ hG)
    (1 / 4) (by norm_num) hgap V inferInstance hV t ht ht4 hEnergy
  exact (show ((k - 1 : ℕ) : ℝ≥0∞) ≤ (Module.finrank ℂ V : ℝ≥0∞) by
    exact_mod_cast hdim).trans hout

end WP.V5.Stage1.FixedEnergy
