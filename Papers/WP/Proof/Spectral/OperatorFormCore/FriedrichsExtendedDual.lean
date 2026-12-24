import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsInclusion
import Papers.WP.Proof.Spectral.OperatorFormCore.Specification
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Extended dual energy of the represented operator of a closed form.
The range condition is recovered from the finite dual score itself. -/

noncomputable section
set_option autoImplicit false

open Set InnerProductSpace
open scoped Topology ENNReal ComplexConjugate

namespace WP.V5.Spectral.OperatorFormCore

universe u v
variable {D : Type u} {H : Type v} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed-form energy of the actual mass value, with infinite energy outside the form range. -/
def extendedInclusionEnergy (j : D →L[ℂ] H) (u : H) : ℝ≥0∞ :=
  ⨅ x : D, ⨅ (_ : j x = u), ENNReal.ofReal (‖x‖ ^ 2 - ‖j x‖ ^ 2)

private def inclusionFormPair (j : D →L[ℂ] H) (x y : D) : ℂ :=
  inner ℂ x y - inner ℂ (j x) (j y)

omit [CompleteSpace D] [CompleteSpace H] in
private theorem inclusionFormPair_self (j : D →L[ℂ] H) (x : D) :
    (inclusionFormPair j x x).re = ‖x‖ ^ 2 - ‖j x‖ ^ 2 := by
  simp only [inclusionFormPair, Complex.sub_re]
  change RCLike.re (inner ℂ x x) - RCLike.re (inner ℂ (j x) (j x)) = _
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]

omit [CompleteSpace D] [CompleteSpace H] in
private theorem form_norm_nonnegative (j : D →L[ℂ] H) (hContr : ‖j‖ ≤ 1) (x : D) :
    0 ≤ ‖x‖ ^ 2 - ‖j x‖ ^ 2 := by
  have hJ := (j.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hContr (norm_nonneg x))
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hJ)

private theorem adjoint_dense_of_injective (j : D →L[ℂ] H) (hInj : Function.Injective j) :
    DenseRange j.adjoint := by
  have hKer : (j.adjoint).rangeᗮ = ⊥ := by
    rw [j.adjoint.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.ker_eq_bot.mpr hInj
  change Dense (j.adjoint.range : Set D)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
    hKer, Submodule.bot_orthogonal_eq_top]
  rfl

private theorem adjoint_injective_of_dense (j : D →L[ℂ] H) (hDense : DenseRange j) :
    Function.Injective j.adjoint := by
  apply LinearMap.ker_eq_bot.mp
  have hClosure : j.range.topologicalClosure = ⊤ := by
    ext x
    change x ∈ closure (range j) ↔ _
    rw [hDense.closure_range]
    exact iff_of_true (mem_univ _) (Submodule.mem_top)
  rw [← j.orthogonal_range, ← Submodule.orthogonal_closure, hClosure, Submodule.top_orthogonal_eq_bot]

variable (j : D →L[ℂ] H) (hj : Function.Injective j) (hjd : DenseRange j) (hContr : ‖j‖ ≤ 1)

local notation "Op" => (inclusionOperator j hj hjd)

private theorem inclusionAdjoint_graph (b : H) :
    (j (j.adjoint b), b - j (j.adjoint b)) ∈ (Op).graph :=
  (inclusionOperator_graph_iff j hj hjd _ _).mpr ⟨b,rfl,rfl⟩

include hContr in
/-- The original Riesz representation yields a nonnegative operator for a contractive mass inclusion. -/
theorem inclusionOperator_nonnegative (v : (Op).domain) : 0 ≤ (inner ℂ (v : H) (Op v)).re := by
  have h : ((v : H), Op v) ∈ (Op).graph := (Op).mem_graph_iff.mpr ⟨v,rfl,rfl⟩
  obtain ⟨x,hx,hrep⟩ := (inclusionOperator_representation j hj hjd _ _).mp h
  rw [← hx, ← hrep x]
  exact (inclusionFormPair_self j x).symm ▸ form_norm_nonnegative j hContr x

include hContr in
private theorem dualEnergy_inclusion_range (x : D) :
    dualEnergy Op (j x) = ENNReal.ofReal (‖x‖ ^ 2 - ‖j x‖ ^ 2) := by
  let s (y : D) : ℝ := 2 * (inclusionFormPair j x y).re - (inclusionFormPair j y y).re
  have hs : Continuous s := by unfold s inclusionFormPair; fun_prop
  have hx : s x = ‖x‖ ^ 2 - ‖j x‖ ^ 2 := by simp only [s, inclusionFormPair_self]; ring
  have hBound (y : D) : s y ≤ s x := by
    rw [hx]
    simp only [s, inclusionFormPair_self]
    rw [inclusionFormPair, Complex.sub_re]
    have hD : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) _ _
    have hH : ‖j x - j y‖ ^ 2 = ‖j x‖ ^ 2 - 2 * (inner ℂ (j x) (j y)).re + ‖j y‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) _ _
    have hN := form_norm_nonnegative j hContr (x - y)
    rw [map_sub] at hN
    linarith only [hD, hH, hN]
  have hCore (v : (Op).domain) : ∃ y : D, j y = (v : H) ∧
      s y = 2 * (inner ℂ (j x) (Op v)).re - (inner ℂ (v : H) (Op v)).re := by
    obtain ⟨y,hy,hrep⟩ := (inclusionOperator_representation j hj hjd _ _).mp
      ((Op).mem_graph_iff.mpr ⟨v,rfl,rfl⟩)
    refine ⟨y,hy,?_⟩
    change 2 * (inner ℂ x y - inner ℂ (j x) (j y)).re -
      (inner ℂ y y - inner ℂ (j y) (j y)).re = _
    rw [hrep x, hrep y, hy]
    rfl
  unfold dualEnergy
  rw [← hx]
  apply le_antisymm
  · apply iSup_le
    intro v
    obtain ⟨y,_,hy⟩ := hCore v
    rw [← hy]
    exact ENNReal.ofReal_le_ofReal (hBound y)
  · let M := ⨆ v : (Op).domain,
      ENNReal.ofReal (2 * (inner ℂ (j x) (Op v)).re - (inner ℂ (v : H) (Op v)).re)
    change ENNReal.ofReal (s x) ≤ M
    have hClosed : IsClosed {y : D | ENNReal.ofReal (s y) ≤ M} :=
      isClosed_le (ENNReal.continuous_ofReal.comp hs) continuous_const
    have hValues : range j.adjoint ⊆ {y : D | ENNReal.ofReal (s y) ≤ M} := by
      rintro _ ⟨b,rfl⟩
      obtain ⟨d,hd,hd'⟩ := (Op).mem_graph_iff.mp (inclusionAdjoint_graph j hj hjd b)
      have hEq (z : D) : inclusionFormPair j z (j.adjoint b) = inner ℂ (j z) (Op d) := by
        rw [hd', inclusionFormPair, j.adjoint_inner_right, inner_sub_right]
      have hdVal : ENNReal.ofReal (2 * (inner ℂ (j x) (Op d)).re - (inner ℂ (d : H) (Op d)).re) ≤ M :=
        le_iSup (fun v : (Op).domain => ENNReal.ofReal
          (2 * (inner ℂ (j x) (Op v)).re - (inner ℂ (v : H) (Op v)).re)) d
      change ENNReal.ofReal (s (j.adjoint b)) ≤ M
      simpa only [s, hEq x, hEq (j.adjoint b), hd] using hdVal
    exact closure_minimal hValues hClosed (adjoint_dense_of_injective j hj x)

private theorem normalized_scalar_for_score (z : ℂ) (hz : z ≠ 0) (d : ℝ) (hd : 0 < d) :
    let r := conj z / ((‖z‖ * d : ℝ) : ℂ)
    ‖r‖ = d⁻¹ ∧ (r * z).re = ‖z‖ / d := by
  dsimp
  have hZ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  constructor
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hZ hd)]
    field_simp
  · rw [div_mul_eq_mul_div, Complex.conj_mul']
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp

omit [CompleteSpace H] in
private theorem inner_scaled_score (u w v : H) (r : ℂ) :
    (inner ℂ u (r • w)).re = (r * inner ℂ u w).re ∧
    (inner ℂ (r • v) (r • w)).re = ‖r‖ ^ 2 * (inner ℂ v w).re := by
  constructor
  · rw [inner_smul_right]
  · rw [inner_smul_right, inner_smul_left]
    change (r * (conj r * inner ℂ v w)).re = _
    rw [← mul_assoc, mul_comm r (conj r), Complex.conj_mul']
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

include hContr in
set_option maxHeartbeats 1000000 in
private theorem finite_dualEnergy_mem_inclusion_range (u : H) (hu : dualEnergy Op u < ∞) : u ∈ range j := by
  let M := (dualEnergy Op u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hScore (d : (Op).domain) : 2 * (inner ℂ u (Op d)).re - (inner ℂ (d : H) (Op d)).re ≤ M :=
    (ENNReal.ofReal_le_iff_le_toReal hu.ne).mp
      (le_iSup (fun v : (Op).domain => ENNReal.ofReal
        (2 * (inner ℂ u (Op v)).re - (inner ℂ (v : H) (Op v)).re)) d)
  have hB (b : H) : ‖inner ℂ u b‖ ≤ (M + 1 + ‖u‖) * ‖j.adjoint b‖ := by
    let x := j.adjoint b
    let z := inner ℂ u (b - j x)
    have hJ : ‖j x‖ ≤ ‖x‖ := (j.le_opNorm x).trans (by
      simpa using mul_le_mul_of_nonneg_right hContr (norm_nonneg x))
    have hZ : ‖z‖ ≤ (M + 1) * ‖x‖ := by
      by_cases hzero : z = 0
      · simp [hzero]; positivity
      have hx0 : x ≠ 0 := by
        intro hx
        have hb : b = 0 := (adjoint_injective_of_dense j hjd) (by simpa [x] using hx)
        exact hzero (by simp [z,hx,hb])
      let r := conj z / ((‖z‖ * ‖x‖ : ℝ) : ℂ)
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨hrN,hrR⟩ := normalized_scalar_for_score z hzero ‖x‖ hxpos
      obtain ⟨d,hd,hd'⟩ := (Op).mem_graph_iff.mp (inclusionAdjoint_graph j hj hjd b)
      have hDiag : (inner ℂ (j x) (b - j x)).re = ‖x‖ ^ 2 - ‖j x‖ ^ 2 := by
        rw [inner_sub_right, ← j.adjoint_inner_right]
        change (inner ℂ x x - inner ℂ (j x) (j x)).re = _
        exact inclusionFormPair_self j x
      have hs := hScore (r • d)
      change 2 * (inner ℂ u (Op (r • d))).re - (inner ℂ (r • (d : H)) (Op (r • d))).re ≤ M at hs
      have hSmul : Op (r • d) = r • Op d := (Op).map_smul r d
      rw [hSmul, hd, hd', (inner_scaled_score u (b - j x) (j x) r).1,
        (inner_scaled_score u (b - j x) (j x) r).2, hDiag] at hs
      change 2 * (r * z).re - ‖r‖ ^ 2 * (‖x‖ ^ 2 - ‖j x‖ ^ 2) ≤ M at hs
      have hScaled : ‖r‖ ^ 2 * (‖x‖ ^ 2 - ‖j x‖ ^ 2) ≤ 1 := by
        rw [show ‖r‖ = ‖x‖⁻¹ from hrN]
        calc
          _ ≤ ‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
          _ = 1 := by field_simp
      rw [show (r * z).re = ‖z‖ / ‖x‖ from hrR] at hs
      apply (div_le_iff₀ hxpos).mp
      linarith only [hs, hScaled, div_nonneg (norm_nonneg z) hxpos.le]
    calc
      ‖inner ℂ u b‖ = ‖z + inner ℂ u (j x)‖ := by simp [z]
      _ ≤ ‖z‖ + ‖inner ℂ u (j x)‖ := norm_add_le _ _
      _ ≤ (M + 1) * ‖x‖ + ‖u‖ * ‖x‖ := add_le_add hZ
        ((norm_inner_le_norm u (j x)).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg u)))
      _ = _ := by unfold x; ring
  let L := (innerSL ℂ u).toLinearMap.extendOfNorm j.adjoint.toLinearMap
  let x : D := (InnerProductSpace.toDual ℂ D).symm L
  refine ⟨x, ?_⟩
  apply ext_inner_right ℂ
  intro b
  rw [← j.adjoint_inner_right]
  calc
    inner ℂ x (j.adjoint b) = L (j.adjoint b) := by
      change (InnerProductSpace.toDual ℂ D x) (j.adjoint b) = _
      simp [x]
    _ = inner ℂ u b := LinearMap.extendOfNorm_eq (adjoint_dense_of_injective j hj) ⟨_,hB⟩ b

include hContr in
/-- Both extended energies coincide for the represented operator, including at vectors outside the form domain. -/
theorem dualEnergy_eq_extendedInclusionEnergy (u : H) :
    dualEnergy Op u = extendedInclusionEnergy j u := by
  by_cases h : u ∈ range j
  · obtain ⟨x,rfl⟩ := h
    rw [dualEnergy_inclusion_range j hj hjd hContr x]
    apply le_antisymm
    · refine le_iInf fun y => le_iInf fun hy => ?_
      rw [hj hy]
    · exact iInf_le_of_le x (iInf_le _ rfl)
  · have hTop : dualEnergy Op u = ∞ := by
      by_contra hFin
      exact h (finite_dualEnergy_mem_inclusion_range j hj hjd hContr u (lt_top_iff_ne_top.mpr hFin))
    rw [hTop]
    refine le_antisymm (le_iInf fun y => le_iInf fun hy => ?_) le_top
    exact (h ⟨y,hy⟩).elim

end WP.V5.Spectral.OperatorFormCore
