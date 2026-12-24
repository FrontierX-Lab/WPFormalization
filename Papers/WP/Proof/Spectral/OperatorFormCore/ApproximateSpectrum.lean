import Papers.WP.Proof.Spectral.V5UnboundedSpectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! The approximate eigenvector criterion on the existing partial operator. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped NNReal Topology

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strict residual bound below at a real value gives the literal two-sided resolvent. -/
theorem isResolventAt_of_residual_lower_bound (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hClosed : A.IsClosed) (value : ℝ)
    (C : ℝ≥0) (hBound : ∀ u : A.domain,
      ‖(u : H)‖ ≤ C * ‖A u - (value : ℂ) • (u : H)‖) :
    IsResolventAt A (value : ℂ) := by
  let S := (ContinuousLinearMap.fst ℂ H H).comp A.graph.subtypeL
  let B : A.graph →L[ℂ] H :=
    (ContinuousLinearMap.snd ℂ H H).comp A.graph.subtypeL - (value : ℂ) • S
  let : IsClosed (A.graph : Set (H × H)) := hClosed
  let : CompleteSpace A.graph := IsClosed.completeSpace_coe
  have hFirst (p : A.graph) : ‖p.val.1‖ ≤ C * ‖B p‖ := by
    obtain ⟨u, hu, hv⟩ := A.mem_graph_iff.mp p.property
    change ‖p.val.1‖ ≤ C * ‖p.val.2 - (value : ℂ) • p.val.1‖
    rw [← hu, ← hv]
    exact hBound u
  have hB (p : A.graph) : ‖p‖ ≤ (1 + ‖(value : ℂ)‖₊ * C + C : ℝ≥0) * ‖B p‖ := by
    change max ‖p.val.1‖ ‖p.val.2‖ ≤ _
    have hSecond : ‖p.val.2‖ ≤ ‖B p‖ + ‖(value : ℂ)‖ * ‖p.val.1‖ := by
      calc
        _ = ‖B p + (value : ℂ) • p.val.1‖ := by
          change ‖p.val.2‖ = ‖p.val.2 - (value : ℂ) • p.val.1 + (value : ℂ) • p.val.1‖
          rw [sub_add_cancel]
        _ ≤ _ := by simpa only [norm_smul] using norm_add_le (B p) ((value : ℂ) • p.val.1)
    apply max_le
    · push_cast
      exact (hFirst p).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (norm_nonneg (B p)))
    · push_cast
      have hAdd := mul_le_mul_of_nonneg_left (hFirst p) (norm_nonneg (value : ℂ))
      nlinarith only [hSecond, hAdd, mul_nonneg C.coe_nonneg (norm_nonneg (B p))]
  have hAnti : AntilipschitzWith (1 + ‖(value : ℂ)‖₊ * C + C) B := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    simpa only [dist_eq_norm, map_sub] using hB (p - q)
  have hRangeClosed : IsClosed (B.range : Set H) := hAnti.isClosed_range B.uniformContinuous
  have hOrth : B.rangeᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    have hAdj : (y, (value : ℂ) • y) ∈ A.adjoint.graph := by
      rw [A.adjoint_graph_eq_graph_adjoint hA.dense_domain, Submodule.mem_adjoint_iff]
      intro a b hab
      let p : A.graph := ⟨(a, b), hab⟩
      have hz := (B.range.mem_orthogonal y).mp hy (B p) ⟨p, rfl⟩
      change inner ℂ (b - (value : ℂ) • a) y = 0 at hz
      change inner ℂ b y - inner ℂ a ((value : ℂ) • y) = 0
      simpa only [inner_sub_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal] using hz
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at hAdj
    have hh := hFirst ⟨(y, (value : ℂ) • y), hAdj⟩
    change ‖y‖ ≤ C * ‖(value : ℂ) • y - (value : ℂ) • y‖ at hh
    simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] using hh
  have hSurj : B.range = ⊤ := by
    have hTop : B.range.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
    exact hRangeClosed.submodule_topologicalClosure_eq.symm.trans hTop
  let E := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hAnti.injective) hSurj
  let R := S.comp E.symm.toContinuousLinearMap
  have hR (y : H) : R y = (E.symm y).val.1 := rfl
  refine ⟨R, ?_, ?_⟩
  · intro y
    let p := E.symm y
    obtain ⟨u, hu, hv⟩ := A.mem_graph_iff.mp p.property
    have hp : p.val.2 - (value : ℂ) • p.val.1 = y := E.apply_symm_apply y
    have huR : (u : H) = R y := hu
    refine ⟨huR ▸ u.property, ?_⟩
    have hU : (⟨R y, huR ▸ u.property⟩ : A.domain) = u := Subtype.ext huR.symm
    rw [hU, hv, hR]
    exact hp
  · intro u
    let p : A.graph := ⟨((u : H), A u), A.mem_graph u⟩
    change R (E p) = _
    rw [hR, E.symm_apply_apply]

/-- Each real spectral value has unit domain vectors with arbitrarily small residual. -/
theorem exists_unit_residual_lt_of_mem_realSpectrum (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hClosed : A.IsClosed) {value : ℝ}
    (hSpec : value ∈ realSpectrum A) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : A.domain, ‖(u : H)‖ = 1 ∧ ‖A u - (value : ℂ) • (u : H)‖ < ε := by
  by_contra! h
  apply hSpec
  let C : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  apply isResolventAt_of_residual_lower_bound A hA hClosed value C
  intro u
  by_cases hU : (u : H) = 0
  · rw [hU, norm_zero]
    exact mul_nonneg C.coe_nonneg (norm_nonneg _)
  have hNu : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hU
  let a : ℂ := ((‖(u : H)‖⁻¹ : ℝ) : ℂ)
  have ha : ‖a‖ = ‖(u : H)‖⁻¹ :=
    (Complex.norm_real _).trans (abs_of_nonneg (inv_nonneg.mpr hNu.le))
  have hUnit : ‖((a • u : A.domain) : H)‖ = 1 := by
    change ‖a • (u : H)‖ = 1
    rw [norm_smul, ha, inv_mul_cancel₀ hNu.ne']
  have hScale : A (a • u) - (value : ℂ) • ((a • u : A.domain) : H) =
      a • (A u - (value : ℂ) • (u : H)) := by
    change A (a • u) - (value : ℂ) • a • (u : H) = _
    rw [show A (a • u) = a • A u from A.toFun.map_smul _ _, smul_sub, smul_comm (value : ℂ)]
  have hε' := h (a • u) hUnit
  rw [hScale, norm_smul, ha, ← div_eq_inv_mul] at hε'
  change ‖(u : H)‖ ≤ ε⁻¹ * _
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hε).2 (by
    rw [mul_comm]
    exact (le_div_iff₀ hNu).1 hε')

end WP.V5.Spectral.OperatorFormCore
