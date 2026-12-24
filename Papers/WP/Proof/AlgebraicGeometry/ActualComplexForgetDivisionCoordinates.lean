import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionAnalytic
/-! Rectification in a detected transverse direction, preserving all tangential coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Finset
open scoped NNReal ENNReal Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {f g : E → ℂ}

theorem inverse {T : E → E} (hT : AnalyticAt ℂ T a) (hTa : T a = a)
    (hD : HasStrictFDerivAt T (ContinuousLinearMap.id ℂ E) a) :
    ∃ U : E → E, AnalyticAt ℂ U a ∧ U a = a ∧
      (∀ᶠ z in 𝓝 a, U (T z) = z) ∧ ∀ᶠ z in 𝓝 a, T (U z) = z := by
  let I := ContinuousLinearEquiv.refl ℂ E
  have h : HasStrictFDerivAt T (I : E →L[ℂ] E) a := hD
  let A := h.toOpenPartialHomeomorph T
  have hs : a ∈ A.source := h.mem_toOpenPartialHomeomorph_source
  have ht : a ∈ A.target := hTa ▸ (show T a ∈ A.target from A.map_source hs)
  have he : A.symm a = a := by
    have e : A.symm (T a) = a := A.left_inv hs
    rwa [hTa] at e
  have hu : AnalyticAt ℂ (A.symm : E → E) a := by
    apply A.analyticAt_symm (i := I) ht
    · rw [he]
      exact hT
    · rw [he]
      exact h.hasFDerivAt.fderiv
  exact ⟨A.symm, hu, he, (A.open_source.eventually_mem hs).mono fun _ hz => A.left_inv hz,
    (A.open_target.eventually_mem ht).mono fun _ hz => A.right_inv hz⟩

theorem rectify (hg : AnalyticAt ℂ g a) (h₀ : g a = 0) (hn : fderiv ℂ g a ≠ 0) :
    ∃ (T U : E → E) (v : E), AnalyticAt ℂ T a ∧ AnalyticAt ℂ U a ∧ T a = a ∧ U a = a ∧
      (∀ᶠ z in 𝓝 a, U (T z) = z) ∧ ∀ᶠ z in 𝓝 a, g (U (T z - g z • v)) = 0 := by
  let L := fderiv ℂ g a
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let v := (L w)⁻¹ • w
  have hv : L v = 1 := by rw [show v = (L w)⁻¹ • w from rfl,
    map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  let T (z : E) := z + (g z - L (z - a)) • v
  have he : T a = a := by simp [T, h₀]
  have hL : AnalyticAt ℂ (fun z => L (z - a)) a :=
    (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have ha : AnalyticAt ℂ T a :=
    analyticAt_id.add ((hg.sub hL).smul analyticAt_const)
  have hId : HasStrictFDerivAt id (ContinuousLinearMap.id ℂ E) a := hasStrictFDerivAt_id a
  have hd : HasStrictFDerivAt (fun z => L (z - a)) L a :=
    L.hasStrictFDerivAt.comp a (hId.sub_const a)
  have hD : HasStrictFDerivAt T (ContinuousLinearMap.id ℂ E) a := by
    have hh : HasStrictFDerivAt g L a := hg.hasStrictFDerivAt
    convert hId.add ((hh.sub hd).smul_const v) using 1
    · rfl
    ext x
    simp
  obtain ⟨U, hu, hu', hl, hr⟩ := inverse ha he hD
  refine ⟨T, U, v, ha, hu, he, hu', hl, ?_⟩
  have hq : ContinuousAt (fun z => T z - g z • v) a :=
    ha.continuousAt.sub (hg.continuousAt.smul continuousAt_const)
  have ht := hq.tendsto
  simp only [he, h₀, zero_smul, sub_zero] at ht
  have key (z : E) : L (T z - a) = g z := by
    simp only [T, map_sub, map_add, map_smul, hv, smul_eq_mul]
    ring
  filter_upwards [ht.eventually hr] with z hz
  rw [← key (U _), hz, sub_right_comm, map_sub, key, map_smul, hv, smul_eq_mul, mul_one, sub_self]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
