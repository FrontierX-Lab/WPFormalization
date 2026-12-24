import Math.Analysis.CompactRegularArcCharts
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! Transverse strips in affine coordinates with tangent end fibres. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- A normal strip whose end fibres can be sheared to lie on the two
prescribed affine boundary lines. -/
def actualNeatStripMap (q : ℝ → ℂ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  q p.1 + p.2 • (Complex.I * deriv q p.1 + c p.1 • deriv q p.1)

theorem actualNeatStripMap_contDiff (q : ℝ → ℂ) (c : ℝ → ℝ)
    (hq : ContDiff ℝ 2 q) (hc : ContDiff ℝ 1 c) : ContDiff ℝ 1 (actualNeatStripMap q c) := by
  have hq' : ContDiff ℝ 1 (deriv q) := (contDiff_succ_iff_deriv.mp hq).2.2
  have hd : ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv q p.1) := hq'.comp contDiff_fst
  have hq₁ : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  exact (hq₁.comp contDiff_fst).add
    (contDiff_snd.smul ((contDiff_const.mul hd).add ((hc.comp contDiff_fst).smul hd)))

private def neatStripShear (c : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + c * p.2,p.2)
  invFun p := (p.1 - c * p.2,p.2)
  map_add' p r := by ext <;> (simp <;> ring)
  map_smul' a p := by ext <;> (simp [smul_eq_mul] <;> ring)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear keeps both derivative directions independent at every
point of the arc. -/
theorem actualNeatStripMap_invertible_at_zero
    (q : ℝ → ℂ) (c : ℝ → ℝ) (hq : ContDiff ℝ 2 q) (hc : ContDiff ℝ 1 c)
    (t : ℝ) (hReg : deriv q t ≠ 0) :
    ∃ D : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt (actualNeatStripMap q c) (D : (ℝ × ℝ) →L[ℝ] ℂ) (t,0) := by
  let d := deriv q t
  let mulD : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 d hReg)
  let S := neatStripShear (c t)
  let D := (S.trans Complex.equivRealProdCLM.symm).trans mulD
  let V (p : ℝ × ℝ) := Complex.I * deriv q p.1 + c p.1 • deriv q p.1
  let A := (ContinuousLinearMap.toSpanSingleton ℝ d).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (V (t,0))
  have hq' : ContDiff ℝ 1 (deriv q) := (contDiff_succ_iff_deriv.mp hq).2.2
  have hd : ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv q p.1) := hq'.comp contDiff_fst
  have hV : ContDiff ℝ 1 V := (contDiff_const.mul hd).add ((hc.comp contDiff_fst).smul hd)
  have hQ : HasFDerivAt (fun p : ℝ × ℝ => q p.1) A (t,0) :=
    ((hq.differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp (t,(0 : ℝ)) hasFDerivAt_fst
  have hD := hasFDerivAt_snd.smul ((hV.differentiable (by simp) (t,0)).hasFDerivAt)
  change HasFDerivAt (fun p : ℝ × ℝ => p.2 • V p)
    ((0 : ℝ) • fderiv ℝ V (t,0) + B) (t,0) at hD
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => p.2 • V p) B (t,0) := by simpa using hD
  have hEq : (D : (ℝ × ℝ) →L[ℝ] ℂ) = A + B := by
    apply ContinuousLinearMap.ext
    intro v
    change d * (Complex.equivRealProdCLM.symm (v.1 + c t * v.2,v.2)) = (A + B) v
    rw [Complex.equivRealProdCLM_symm_apply]
    simp only [A,B,V,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,
      Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
    change d * ((v.1 : ℂ) + c t * v.2 + v.2 * Complex.I) =
      (v.1 : ℂ) * d + v.2 * (Complex.I * d + c t * d)
    ring
  exact ⟨D,hEq.symm ▸ hQ.add h0⟩

private theorem exists_contDiff_one_openPartialHomeomorph_of_compact_embedding
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (hK : IsCompact K) (F : X → Y) (hF : ContDiff ℝ 1 F)
    (hKInj : InjOn F K)
    (hD : ∀ x ∈ K, ∃ D : X ≃L[ℝ] Y, HasFDerivAt F (D : X →L[ℝ] Y) x)
    (V : Set Y) (hV : IsOpen V) (hKV : F '' K ⊆ V) :
    ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = F ∧ K ⊆ e.source ∧ e.target ⊆ V := by
  classical
  let good := (fderiv ℝ F) ⁻¹' range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y)
  have hGood : IsOpen good := ContinuousLinearEquiv.isOpen.preimage (hF.continuous_fderiv (by simp))
  have hKGood : K ⊆ good := by
    intro x hx
    obtain ⟨D, hD⟩ := hD x hx
    exact ⟨D, hD.fderiv.symm⟩
  have hLocal (x : X) (hx : x ∈ good) :
      ∃ e : OpenPartialHomeomorph X Y, (e : X → Y) = F ∧ x ∈ e.source := by
    obtain ⟨D, hD⟩ := hx
    have hFD : HasFDerivAt F (D : X →L[ℝ] Y) x := by
      rw [hD]
      exact (hF.differentiable (by simp) x).hasFDerivAt
    have hSmooth : ContDiffAt ℝ 1 F x := hF.contDiffAt
    let e := hSmooth.toOpenPartialHomeomorph F hFD (by simp)
    have heX : x ∈ e.source := hSmooth.mem_toOpenPartialHomeomorph_source hFD (by simp)
    exact ⟨e, rfl, heX⟩
  obtain ⟨W, hW, hKW, hWInj⟩ := exists_open_injective_neighborhood_of_compact_local_injOn
    hK F hF.continuous hKInj (fun x hx => by
      obtain ⟨e, he, hxe⟩ := hLocal x (hKGood hx)
      exact ⟨e.source, e.open_source, hxe, he ▸ e.injOn⟩)
  let U := (W ∩ good) ∩ F ⁻¹' V
  have hU : IsOpen U := (hW.inter hGood).inter (hV.preimage hF.continuous)
  have hKU : K ⊆ U := fun x hx =>
    ⟨⟨hKW hx, hKGood hx⟩, hKV (mem_image_of_mem F hx)⟩
  have hUInj : InjOn F U := hWInj.mono (fun _ hx => hx.1.1)
  have hOpen : IsOpenMap (fun x : U => F x.val) := by
    intro S hS
    let A := ((↑) : U → X) '' S
    have hA : IsOpen A := hU.isOpenMap_subtype_val S hS
    rw [show (fun x : U => F x.val) '' S = F '' A from (image_image _ _ _).symm]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := by
      obtain ⟨z, _, rfl⟩ := hx
      exact z.property
    obtain ⟨j, hj, hxJ⟩ := hLocal x hxU.1.2
    have hJOpen : IsOpen (j '' (A ∩ j.source)) :=
      j.isOpen_image_of_subset_source (hA.inter j.open_source) inter_subset_right
    have hJMap : F x ∈ j '' (A ∩ j.source) :=
      ⟨x, ⟨hx, hxJ⟩, congrFun hj x⟩
    apply mem_of_superset (hJOpen.mem_nhds hJMap)
    rw [hj]
    exact image_mono inter_subset_left
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hUInj.toPartialEquiv F U)
    hF.continuous.continuousOn hOpen hU
  have he : (e : X → Y) = F := rfl
  have heSource : e.source = U := rfl
  have heTarget : e.target = F '' U := rfl
  refine ⟨e, he, heSource.symm ▸ hKU, ?_⟩
  · rw [heTarget]
    exact image_subset_iff.mpr inter_subset_right

/-- A single smooth strip chart on the compact arc uses its original
parameter and has affine end fibres on the prescribed walls. -/
theorem exists_actual_neat_affine_strip_chart
    (q : ℝ → ℂ) (hq : ContDiff ℝ 2 q) (hInj : InjOn q (Icc 0 1))
    (hReg : ∀ t ∈ Icc 0 1, deriv q t ≠ 0)
    (f₀ f₁ : ℂ →ᴬ[ℝ] ℝ) (h₀ : f₀ (q 0) = 0) (h₁ : f₁ (q 1) = 0)
    (hD₀ : f₀.contLinear (deriv q 0) ≠ 0) (hD₁ : f₁.contLinear (deriv q 1) ≠ 0)
    (V : Set ℂ) (hV : IsOpen V) (hQ : q '' Icc 0 1 ⊆ V) :
    ∃ F : ℝ × ℝ → ℂ, ∃ E : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      ContDiff ℝ 1 F ∧ (E : ℝ × ℝ → ℂ) = F ∧ (Icc 0 1 ×ˢ {(0 : ℝ)}) ⊆ E.source ∧
      E.target ⊆ V ∧ (∀ t, F (t,0) = q t) ∧
      (∀ s, f₀ (F (0,s)) = 0) ∧ ∀ s, f₁ (F (1,s)) = 0 := by
  let c₀ := -(f₀.contLinear (Complex.I * deriv q 0) / f₀.contLinear (deriv q 0))
  let c₁ := -(f₁.contLinear (Complex.I * deriv q 1) / f₁.contLinear (deriv q 1))
  let c (t : ℝ) := (1 - t) * c₀ + t * c₁
  let F := actualNeatStripMap q c
  have hc : ContDiff ℝ 1 c := by dsimp [c]; fun_prop
  have hF := actualNeatStripMap_contDiff q c hq hc
  have hZero (t : ℝ) : F (t,0) = q t := by simp [F,actualNeatStripMap]
  let K := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  have hDK (x : ℝ × ℝ) (hx : x ∈ K) : ∃ D : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt F (D : (ℝ × ℝ) →L[ℝ] ℂ) x := by
    obtain ⟨t,s⟩ := x
    have hs : s = 0 := hx.2
    subst s
    exact actualNeatStripMap_invertible_at_zero q c hq hc t (hReg t hx.1)
  have hKInj : InjOn F K := by
    rintro ⟨t,s⟩ ht ⟨v,w⟩ hv he
    have hs : s = 0 := ht.2
    have hw : w = 0 := hv.2
    subst s; subst w
    rw [hZero,hZero] at he
    exact Prod.ext (hInj ht.1 hv.1 he) rfl
  have hKV : F '' K ⊆ V := by
    rintro _ ⟨⟨t,s⟩,ht,rfl⟩
    have hs : s = 0 := ht.2
    subst s
    rw [hZero]
    exact hQ (mem_image_of_mem _ ht.1)
  obtain ⟨E,hE,hKE,hEV⟩ := exists_contDiff_one_openPartialHomeomorph_of_compact_embedding
    (isCompact_Icc.prod isCompact_singleton) F hF hKInj hDK V hV hKV
  have hEnd (f : ℂ →ᴬ[ℝ] ℝ) (t : ℝ) (ht : f (q t) = 0) (hs : f.contLinear (deriv q t) ≠ 0)
      (hc : c t = -(f.contLinear (Complex.I * deriv q t) / f.contLinear (deriv q t))) :
      ∀ s, f (F (t,s)) = 0 := by
    intro s
    change f (q t + s • (Complex.I * deriv q t + c t • deriv q t)) = 0
    rw [add_comm, ← vadd_eq_add, f.map_vadd, vadd_eq_add, ht, add_zero, map_smul, map_add, map_smul,
      hc, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  exact ⟨F,E,hF,hE,hKE,hEV,hZero,
    hEnd f₀ 0 h₀ hD₀ (by simp [c,c₀]),hEnd f₁ 1 h₁ hD₁ (by simp [c,c₁])⟩

end WP.Spectral.RelativeGeodesic
