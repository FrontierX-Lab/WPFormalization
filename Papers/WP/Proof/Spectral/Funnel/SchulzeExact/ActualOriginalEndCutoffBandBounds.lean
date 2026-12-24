import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndCutoffProfiles

/-! The actual radial cutoffs have bounded values and give the two
separated transitions in the common retained physical band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.UniformCusps

/-- Both types of exact original radial cutoff have multiplier norm at most one. -/
theorem actual_original_end_area_cutoff_abs_le_one (j : Fin 3) (l u a : ℝ) :
    |actualOriginalEndAreaCutoff j l u a| ≤ 1 := by
  induction j using Fin.lastCases with
  | last =>
    rw [actualOriginalEndAreaCutoff,Fin.lastCases_last]
    exact Real.abs_sin_le_one _
  | cast i =>
    rw [actualOriginalEndAreaCutoff,Fin.lastCases_castSucc]
    unfold reciprocalHeightExteriorCutoff
    split
    · exact Real.abs_sin_le_one _
    · rw [abs_one]

private theorem positive_original_end_exterior_cutoff {a b x : ℝ} (hab : a < b) (hx : a < x) :
    0 < physicalEndExteriorCutoff a b x := by
  let r := Real.smoothTransition ((x-a)/(b-a))
  have hr : 0 < r := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hx) (sub_pos.mpr hab))
  have hr₁ : r ≤ 1 := Real.smoothTransition.le_one _
  change 0 < Real.sin ((Real.pi / 2) * r)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · calc
      _ ≤ (Real.pi / 2) * 1 := mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ < Real.pi := by linarith only [Real.pi_pos]

/-- Inside the retained upper radial bound the exact cutout is nonzero,
so the corresponding original closed band lies in the same end chart. -/
theorem actual_original_end_area_cutoff_pos (j : Fin 3) {l u a : ℝ}
    (hl : 0 < l) (hlu : l < u) (ha : 0 < a) (hau : a < u) :
    0 < actualOriginalEndAreaCutoff j l u a := by
  induction j using Fin.lastCases with
  | last =>
    rw [actualOriginalEndAreaCutoff,Fin.lastCases_last]
    exact positive_original_end_exterior_cutoff (neg_lt_neg hlu) (neg_lt_neg hau)
  | cast i =>
    have hu := hl.trans hlu
    rw [actualOriginalEndAreaCutoff,Fin.lastCases_castSucc,
      reciprocalHeightExteriorCutoff,ite_eq_left ha]
    exact positive_original_end_exterior_cutoff ((inv_lt_inv₀ hu hl).mpr hlu)
      ((inv_lt_inv₀ hu ha).mpr hau)

private theorem reciprocal_uniform_height_lt {a b : ℝ} (h : a < b) :
    (uniformHeight a)⁻¹ < (uniformHeight b)⁻¹ := by
  simp only [uniformHeight,one_div,inv_inv]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr h) (by norm_num)

/-- The six original area levels are strictly ordered in every end.
The common compact band contains both actual transition intervals. -/
theorem actual_original_end_cutoff_level_order (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (hAB₁ : A < B₁) (hB₁A₁ : B₁ < A₁) (hA₁B₂ : A₁ < B₂)
    (hB₂A₂ : B₂ < A₂) :
    let L := actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂
    0 < L.observerInner ∧ L.observerInner < L.observerOuter ∧
      L.observerOuter < L.kappaInner ∧ L.kappaInner < L.kappaOuter ∧
      L.kappaOuter < L.outerInner ∧ L.outerInner < L.outerOuter := by
  dsimp only
  induction j using Fin.lastCases with
  | last =>
    rw [actualOriginalEndCutoffLevels,Fin.lastCases_last]
    exact ⟨hB,hBA,hAB₁,hB₁A₁,hA₁B₂,hB₂A₂⟩
  | cast i =>
    rw [actualOriginalEndCutoffLevels,Fin.lastCases_castSucc]
    exact ⟨inv_pos.mpr (uniform_height_pos e he),reciprocal_uniform_height_lt hem,
      reciprocal_uniform_height_lt (hm.trans_lt (by norm_num)),
      reciprocal_uniform_height_lt (by norm_num),
      reciprocal_uniform_height_lt (by norm_num),reciprocal_uniform_height_lt (by norm_num)⟩

/-- The original cyclic cover reads the bounded radial profile on every
point of the support and preserves the same bound off that support. -/
theorem actual_original_cutoff_abs_le_one_of_radial_readout
    {H G : Subgroup SL(2, ℝ)} [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ]
    {p : ℝ × ℝ → ℍ} {U : Set ℝ} (P : ActualCyclicAreaData H p U) (hHG : H ≤ G)
    (V : Set ℍ) (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (χ : OrbitSurface G → ℝ) (hSupp : tsupport χ ⊆ OrbitSurface.projection G '' V)
    (j : Fin 3) (l u : ℝ)
    (hRead : ∀ x : ℝ × ℝ, x.1 ∈ U → actualGreenEndCutoffLift V χ (p x) =
      actualOriginalEndAreaCutoff j l u x.1) : ∀ x, |χ x| ≤ 1 := by
  intro x
  by_cases hx : x ∈ OrbitSurface.projection G '' V
  · obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨q,hq,hEq⟩ : OrbitSurface.projection H y ∈
        (OrbitSurface.projection H ∘ p) '' (U ×ˢ Ico 0 1) := by
      rw [P.periodCover]
      exact mem_univ _
    have hIn : p q ∈ V := by
      rw [← hSat]
      exact ⟨y,hy,hEq.symm⟩
    have hEqG := congrArg (SubgroupLoops.inclusion H G hHG) hEq
    change OrbitSurface.projection G (p q) = OrbitSurface.projection G y at hEqG
    have h := hRead q hq.1
    rw [actualGreenEndCutoffLift,indicator_of_mem hIn,Function.comp_apply,hEqG] at h
    rw [h]
    exact actual_original_end_area_cutoff_abs_le_one j l u q.1
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h)),abs_zero]
    exact zero_le_one

end WP.V5.Spectral.SchulzeExact
