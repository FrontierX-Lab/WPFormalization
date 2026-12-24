import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonEndpointBlend
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonEdgeNeighborhood
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Globally continuous extensions of the two original vertex rails
can be blended on disjoint end intervals. Each interior point retains
the original affine floor and a strictly transverse local chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology

namespace WP.V5.Stage1.GeodesicNeighborhood

def smoothDartRibbonBlend (L R : (ℝ × ℝ) → (ℝ × ℝ)) (l h : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  p + ribbonLeftWeight l p.1 • (L p - p) + ribbonRightWeight h p.1 • (R p - p)

theorem smoothDartRibbonBlend_continuous (L R : (ℝ × ℝ) → (ℝ × ℝ))
    (hL : Continuous L) (hR : Continuous R) (l h : ℝ) :
    Continuous (smoothDartRibbonBlend L R l h) := by
  have hA := (ribbonLeftWeight_contDiff l).continuous.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hB := (ribbonRightWeight_contDiff h).continuous.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  exact (continuous_id.add (hA.smul (hL.sub continuous_id))).add (hB.smul (hR.sub continuous_id))

theorem smoothDartRibbonBlend_floor (L R : (ℝ × ℝ) → (ℝ × ℝ)) (l h s : ℝ)
    (hL : L (s,0) = (s,0)) (hR : R (s,0) = (s,0)) :
    smoothDartRibbonBlend L R l h (s,0) = (s,0) := by
  simp [smoothDartRibbonBlend,hL,hR]

theorem smoothDartRibbonBlend_eq_left (L R : (ℝ × ℝ) → (ℝ × ℝ)) (l h s r : ℝ)
    (hl : 0 < l) (hh : h < 1) (hOrder : l < h) (hs : s ≤ l/2) :
    smoothDartRibbonBlend L R l h (s,r) = L (s,r) := by
  have hs' : s ≤ h := by linarith
  rw [smoothDartRibbonBlend,ribbonLeftWeight_eq_one l s hl hs,
    ribbonRightWeight_eq_zero h s hh hs']
  simp

theorem smoothDartRibbonBlend_eq_right (L R : (ℝ × ℝ) → (ℝ × ℝ)) (l h s r : ℝ)
    (hl : 0 < l) (hh : h < 1) (hOrder : l < h) (hs : (h+1)/2 ≤ s) :
    smoothDartRibbonBlend L R l h (s,r) = R (s,r) := by
  have hs' : l ≤ s := by linarith
  rw [smoothDartRibbonBlend,ribbonLeftWeight_eq_zero l s hl hs',
    ribbonRightWeight_eq_one h s hh hs]
  simp

theorem smoothDartRibbonBlend_transverse (L R : (ℝ × ℝ) → (ℝ × ℝ)) (l h s r : ℝ)
    (hl : 0 < l) (hh : h < 1) (hOrder : l < h) (hr : 0 < r)
    (hL : s ≤ l → 0 < (L (s,r)).2) (hR : h ≤ s → 0 < (R (s,r)).2) :
    0 < (smoothDartRibbonBlend L R l h (s,r)).2 := by
  obtain ⟨ha,hb,hc⟩ := ribbon_weights_nonnegative l h s hl hh hOrder.le
  let a := ribbonLeftWeight l s
  let b := ribbonRightWeight h s
  change 0 ≤ 1-a-b at hc
  have he : (smoothDartRibbonBlend L R l h (s,r)).2 =
      (1-a-b)*r + a*(L (s,r)).2 + b*(R (s,r)).2 := by
    change r + a * ((L (s,r)).2 - r) + b * ((R (s,r)).2 - r) = _
    ring
  rw [he]
  rcases lt_trichotomy a 0 with ha' | ha' | ha'
  · exact (not_lt_of_ge ha ha').elim
  · rcases lt_trichotomy b 0 with hb' | hb' | hb'
    · exact (not_lt_of_ge hb hb').elim
    · simpa only [ha',hb',sub_zero,one_mul,zero_mul,add_zero] using hr
    · have he : h ≤ s := le_of_not_ge fun h' =>
        hb'.ne' (ribbonRightWeight_eq_zero h s hh h')
      exact add_pos_of_nonneg_of_pos
        (by simpa only [ha',zero_mul,add_zero] using mul_nonneg hc hr.le)
        (mul_pos hb' (hR he))
  · have hs : s ≤ l := le_of_not_ge fun h' => ha'.ne' (ribbonLeftWeight_eq_zero l s hl h')
    have hb' : b = 0 := ribbonRightWeight_eq_zero h s hh (hs.trans hOrder.le)
    rw [hb',zero_mul,add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by simpa only [hb',sub_zero] using hc) hr.le)
      (mul_pos ha' (hL hs))

/-- The literal zero rail fixes the longitudinal differential in the
same physical affine edge frame. -/
theorem ribbon_rail_differential_longitudinal
    (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hL : HasStrictFDerivAt f L (s,0)) (hFloor : ∀ᶠ t in 𝓝 s, f (t,0) = (t,0)) :
    L (1,0) = (1,0) := by
  have hLine : HasDerivAt (fun t : ℝ => (t,(0 : ℝ))) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
  have h := hL.hasFDerivAt.comp_hasDerivAt s hLine
  have hFloor' : (fun t : ℝ => f (t,0)) =ᶠ[𝓝 s] (fun t : ℝ => (t,(0 : ℝ))) := hFloor
  exact (h.congr_of_eventuallyEq hFloor'.symm).unique hLine

private theorem exists_ribbon_blend_one_local_chart
    (f : ℝ × ℝ → ℝ × ℝ) (a : ℝ → ℝ) (s : ℝ)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hf : HasStrictFDerivAt f L (s,0))
    (ha : ContDiff ℝ 1 a) (he : f (s,0) = (s,0))
    (hL : L (1,0) = (1,0)) (hTrans : 0 < (L (0,1)).2)
    (ha₀ : 0 ≤ a s) (ha₁ : a s ≤ 1) :
    ∃ (E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (s,0) ∈ E.source ∧
      (∀ p, E p = p + a p.1 • (f p - p)) ∧ HasStrictFDerivAt E D (s,0) ∧ 0 < (D (0,1)).2 := by
  let I₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.id ℝ _
  let P : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hId : HasStrictFDerivAt (fun p : ℝ × ℝ => p) I₀ (s,0) := I₀.hasStrictFDerivAt
  have ha' : HasStrictDerivAt a (deriv a s) s := ha.contDiffAt.hasStrictDerivAt (by norm_num)
  obtain ⟨E,hE,hVal⟩ := exists_ribbon_rail_blend_homeomorph id f a s (deriv a s) I₀ L
    hId hf ha' he rfl hL (by norm_num [I₀]) hTrans ha₀ ha₁
  have hA := ha'.hasStrictFDerivAt.comp (s,0) P.hasStrictFDerivAt
  let D := I₀ + a s • (L - I₀)
  have hD : HasStrictFDerivAt (fun p : ℝ × ℝ => p + a p.1 • (f p - p)) D (s,0) := by
    have hx := hId.add (hA.smul (hf.sub hId))
    have h0 : (f - (fun p : ℝ × ℝ => p)) (s,0) = 0 := sub_eq_zero.mpr he
    rw [h0,ContinuousLinearMap.smulRight_zero,add_zero] at hx
    exact hx
  have hDP : 0 < (D (0,1)).2 := by
    have hMix : (D (0,1)).2 = 1 - a s + a s * (L (0,1)).2 := by
      change 1 + a s * ((L (0,1)).2 - 1) = _
      ring
    rw [hMix]
    rcases eq_or_lt_of_le ha₀ with h | h
    · simp [←h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha₁) (mul_pos h hTrans)
  refine ⟨E,D,hE,hVal,?_,hDP⟩
  exact hD.congr_of_eventuallyEq (Eventually.of_forall fun p => (hVal p).symm)

/-- Any interior point of the blended strip has an ambient local
homeomorphism with positive signed transverse differential. -/
theorem smoothDartRibbonBlend_local_chart
    (L R : ℝ × ℝ → ℝ × ℝ) (l h s : ℝ)
    (hl : 0 < l) (hh : h < 1) (hOrder : l < h)
    (hL : s ≤ l → ∃ D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt L D (s,0) ∧ L (s,0) = (s,0) ∧ D (1,0) = (1,0) ∧ 0 < (D (0,1)).2)
    (hR : h ≤ s → ∃ D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt R D (s,0) ∧ R (s,0) = (s,0) ∧ D (1,0) = (1,0) ∧ 0 < (D (0,1)).2) :
    ∃ (E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (s,0) ∈ E.source ∧
      (∀ᶠ p in 𝓝 (s,(0 : ℝ)), E p = smoothDartRibbonBlend L R l h p) ∧
      HasStrictFDerivAt (smoothDartRibbonBlend L R l h) D (s,0) ∧ 0 < (D (0,1)).2 := by
  have hLeftZero (hs : l < s) : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,0), ribbonLeftWeight l p.1 = 0 := by
    filter_upwards [(continuous_fst.continuousAt : ContinuousAt Prod.fst (s,(0 : ℝ))).eventually
        (Ioi_mem_nhds hs)] with p hp
    exact ribbonLeftWeight_eq_zero _ _ hl hp.le
  have hRightZero (hs : s < h) : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,0), ribbonRightWeight h p.1 = 0 := by
    filter_upwards [(continuous_fst.continuousAt : ContinuousAt Prod.fst (s,(0 : ℝ))).eventually
        (Iio_mem_nhds hs)] with p hp
    exact ribbonRightWeight_eq_zero _ _ hh hp.le
  rcases le_or_gt s l with hs | hs
  · obtain ⟨D,hD,hFloor,hLong,hTrans⟩ := hL hs
    obtain ⟨E,M,hE,hVal,hDeriv,hM⟩ := exists_ribbon_blend_one_local_chart
      L (ribbonLeftWeight l) s D hD (ribbonLeftWeight_contDiff l) hFloor hLong hTrans
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    have hEq : (fun p => E p) =ᶠ[𝓝 (s,(0 : ℝ))] smoothDartRibbonBlend L R l h := by
      filter_upwards [hRightZero (hs.trans_lt hOrder)] with p hp
      simp [hVal,smoothDartRibbonBlend,hp]
    exact ⟨E,M,hE,hEq,hDeriv.congr_of_eventuallyEq hEq,hM⟩
  · rcases le_or_gt h s with hr | hr
    · obtain ⟨D,hD,hFloor,hLong,hTrans⟩ := hR hr
      obtain ⟨E,M,hE,hVal,hDeriv,hM⟩ := exists_ribbon_blend_one_local_chart
        R (ribbonRightWeight h) s D hD (ribbonRightWeight_contDiff h) hFloor hLong hTrans
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      have hEq : (fun p => E p) =ᶠ[𝓝 (s,(0 : ℝ))] smoothDartRibbonBlend L R l h := by
        filter_upwards [hLeftZero hs] with p hp
        simp [hVal,smoothDartRibbonBlend,hp]
      exact ⟨E,M,hE,hEq,hDeriv.congr_of_eventuallyEq hEq,hM⟩
    · let E := OpenPartialHomeomorph.refl (ℝ × ℝ)
      let D := ContinuousLinearMap.id ℝ (ℝ × ℝ)
      have hEq : (fun p => E p) =ᶠ[𝓝 (s,(0 : ℝ))] smoothDartRibbonBlend L R l h := by
        filter_upwards [hLeftZero hs,hRightZero hr] with p h₀ h₁
        simp [E,smoothDartRibbonBlend,h₀,h₁]
      have hD : HasStrictFDerivAt E D (s,0) := D.hasStrictFDerivAt
      refine ⟨E,D,mem_univ _,hEq,hD.congr_of_eventuallyEq hEq,?_⟩
      norm_num [D]

end WP.V5.Stage1.GeodesicNeighborhood
