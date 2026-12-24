import Papers.WP.Proof.Spectral.Cusps.ShortPantsWindowForm
import Papers.WP.Proof.Spectral.Supercritical.PointPrefix.Identity

/-! The complementary Rayleigh estimate uses the original point measure
and its exact finite-dimensional positive window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Stage1.FermiCollar.ApprovedClassical

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
local notation "H" => ActualPDE.L2Space Γ
local notation "A" => ActualOperator.laplacian Γ hG
local notation "E" => energy Γ hG

set_option maxHeartbeats 4300000 in
-- The equality transports the weak differential form through the complex L² scalar action.
private theorem actual_form_scaled_le (u : H) (a : ℂ) :
    E (a • u) ≤ ENNReal.ofReal (‖a‖ ^ 2) * E u := by
  by_cases ha : a = 0
  · subst a
    rw [zero_smul,energy_zero_of_nonnegative Γ hG (ActualOperator.laplacian_nonnegative Γ hG)]
    exact bot_le
  · apply iSup_le
    intro w
    let v := a⁻¹ • w
    have he : a • v = w := by
      simp only [v,smul_smul,mul_inv_cancel₀ ha,one_smul]
    let test (x : H) (v : (ActualOperator.laplacian Γ hG).domain) :=
      2 * (inner ℂ x (A v)).re - (inner ℂ (v : H) (A v)).re
    change ENNReal.ofReal (test (a • u) w) ≤ _
    rw [← he]
    have hTest : ENNReal.ofReal (test u v) ≤ E u := le_iSup_of_le v le_rfl
    have hr (x y : H) : (inner ℂ (a • x) (a • y)).re =
        ‖a‖ ^ 2 * (inner ℂ x y).re := by
      rw [inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
        ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hq : test (a • u) (a • v) = ‖a‖ ^ 2 * test u v := by
      dsimp only [test]
      rw [LinearPMap.map_smul,Submodule.coe_smul,hr,hr]
      ring
    rw [hq,ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul' le_rfl hTest

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
theorem actual_window_perp_zero (t : ℝ) :
    actualWindowSpace Γ hG t ≤ (ActualOperator.laplacian Γ hG).kerᗮ := by
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hform := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hself] at hform
  have hker : eigenspace A 0 = (ActualOperator.laplacian Γ hG).ker := by
    simp [eigenspace,LinearPMap.ker]
  rw [← hker]
  refine iSup_le fun e => ?_
  exact (partial_eigenspaces_orthogonal A hform e.val.val 0 e.property.1.ne').le

set_option maxHeartbeats 4300000 in
-- The form estimate moves between the projection, the closed operator, and its form domain.
/-- Both pieces of the actual positive-window split contract the literal
quadratic form, including at vectors only in the weak form domain. -/
theorem actual_window_form_contracts (t : ℝ) (f : H) :
    E (actualClosedWindowProjection Γ hG t f) ≤ E f ∧
      E (f - actualClosedWindowProjection Γ hG t f) ≤ E f := by
  let := actualWindowSpace_finite Γ hG t
  rw [actualClosedWindowProjection_eq Γ hG t]
  let u := actualWindowProjection Γ hG t f
  let w : (ActualOperator.laplacian Γ hG).domain := ⟨u,projection_in_operator_domain Γ hG t f⟩
  have hAw := actual_window_invariant Γ hG t u (projection_mem_window Γ hG t f)
  have hOrth : inner ℂ (f-u) (A w) = 0 :=
    (actualWindowSpace Γ hG t).inner_left_of_mem_orthogonal hAw (projection_complement_mem Γ hG t f)
  have h := (actual_form_diagonal_of_domain Γ hG (f-u) w hOrth).2
  change E (f-u) ≤ E (f-u+u) ∧ E u ≤ E (f-u+u) at h
  rw [sub_add_cancel] at h
  exact h.symm

set_option maxHeartbeats 4300000 in
-- The Rayleigh estimate assembles the zero-mode and positive-window exclusions on the actual L².
/-- The portion orthogonal to the constant and the entire positive low
window has Rayleigh lower bound t in the same form. -/
theorem actual_window_complement_form_ge
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (t : ℝ) (ht : 0 < t) (htq : t < 1 / 4) (x : H)
    (hx : x ∈ (actualWindowSpace Γ hG t)ᗮ)
    (hx0 : x ∈ (ActualOperator.laplacian Γ hG).kerᗮ) :
    ENNReal.ofReal (t * ‖x‖ ^ 2) ≤ E x := by
  classical
  by_contra! h
  have hne : x ≠ 0 := by
    intro he
    subst x
    simp only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,ENNReal.ofReal_zero] at h
    exact not_lt_zero h
  let W := actualWindowSpace Γ hG t
  let L : Submodule ℂ H := ℂ ∙ x
  let V := L ⊔ W
  let : FiniteDimensional ℂ W := actualWindowSpace_finite Γ hG t
  let : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
  let : FiniteDimensional ℂ V := inferInstanceAs (FiniteDimensional ℂ (L ⊔ W : Submodule ℂ H))
  have hSpan (K : Submodule ℂ H) (hk : x ∈ K) : L ≤ K :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hk)
  have hL : L ≤ Wᗮ := hSpan Wᗮ hx
  have hDis : Disjoint L W := by
    apply Submodule.disjoint_def.mpr
    intro y hy hwy
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal W y).mp (hL hy) y hwy)
  have hDim : Module.finrank ℂ V = 1 + Module.finrank ℂ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [hDis.eq_bot,finrank_bot,add_zero,finrank_span_singleton hne] at h
    exact h
  have hV : V ≤ (ActualOperator.laplacian Γ hG).kerᗮ :=
    sup_le (hSpan _ hx0) (actual_window_perp_zero Γ hG t)
  have hUpper (f : H) (hf : f ∈ V) : E f ≤ ENNReal.ofReal (t * ‖f‖ ^ 2) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    let w : (ActualOperator.laplacian Γ hG).domain := ⟨v,actual_window_le_operator_domain Γ hG t hv⟩
    have ha : a • x ∈ Wᗮ := Wᗮ.smul_mem a hx
    have hPair : inner ℂ (a • x) (A w) = 0 :=
      W.inner_left_of_mem_orthogonal (actual_window_invariant Γ hG t v hv) ha
    have hMass : ‖a • x + v‖ ^ 2 = ‖a • x‖ ^ 2 + ‖v‖ ^ 2 := by
      simpa only [pow_two] using
        (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (W.inner_left_of_mem_orthogonal hv ha))
    have hx' : E (a • x) ≤ ENNReal.ofReal (t * ‖a • x‖ ^ 2) := by
      calc
        _ ≤ ENNReal.ofReal (‖a‖ ^ 2) * E x := actual_form_scaled_le Γ hG x a
        _ ≤ ENNReal.ofReal (‖a‖ ^ 2) * ENNReal.ofReal (t * ‖x‖ ^ 2) := mul_le_mul' le_rfl h.le
        _ = _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _),norm_smul]
          congr 1
          ring
    calc
      E (a • x + v) ≤ E (a • x) + E v := (actual_form_diagonal_of_domain Γ hG _ w hPair).1
      _ ≤ _ + _ := add_le_add hx' (actual_window_form_le Γ hG t ht.le v hv)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),hMass,mul_add]
  have hEss : essentialRealSpectrum A ∩ Iio (1/4 : ℝ) = ∅ := by
    rw [(ActualOperator.finite_area_noncompact_spectrum Γ hG hnc).2.1,Ici_inter_Iio,Ico_self]
  have hc := actual_complete_form_minmax Γ hG (ActualOperator.laplacian_selfAdjoint Γ hG)
    (ActualOperator.laplacian_nonnegative Γ hG) (1/4) (by norm_num) hEss V inferInstance hV
    t ht htq hUpper
  rw [← WP.V5.Stage1.PointPrefix.actual_lowEnergy_prefix_eq_point
    Γ hG t htq, actualLowMeasure_window_eq_finrank Γ hG t, hDim] at hc
  have hNat : 1 + Module.finrank ℂ W ≤ Module.finrank ℂ W := by exact_mod_cast hc
  omega

end WP.V5.Spectral.ShortPantsResidual
