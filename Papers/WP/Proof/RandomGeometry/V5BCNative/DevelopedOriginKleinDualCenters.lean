import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinNullFoldPlane

/-! The physical center of an actual lifted atlas plane is either its
cubic point or its original folded ideal cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

theorem kleinPhysicalSupport_eq_coordinates (p : ℂ) (c : ℝ) (q : ℂ) :
    kleinPhysicalSupport p c q = c*(1-(p.re*q.re+p.im*q.im)) := by
  simp only [kleinPhysicalSupport,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- A positive linear combination of two physical support planes has the
corresponding weighted center. Both endpoints may lie on the ideal circle. -/
theorem kleinPhysicalSupport_eq_combination_iff (p q z : ℂ) (a b c s t : ℝ) :
    (∀ x, kleinPhysicalSupport z c x =
      s*kleinPhysicalSupport p a x+t*kleinPhysicalSupport q b x) ↔
    c = s*a+t*b ∧ c • z = (s*a) • p+(t*b) • q := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have hI := h Complex.I
    simp only [kleinPhysicalSupport_eq_coordinates,Complex.zero_re,Complex.zero_im,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
      zero_add,add_zero,sub_zero] at h₀ h₁ hI
    refine ⟨h₀,Complex.ext ?_ ?_⟩
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
      linear_combination h₀-h₁
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
      linear_combination h₀-hI
  · rintro ⟨h₀,h⟩ x
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hr hi
    simp only [kleinPhysicalSupport_eq_coordinates]
    linear_combination h₀-x.re*hr-x.im*hi

/-- The positive physical supports in the convex hull of two such planes
correspond precisely to the closed Klein chord of their centers. -/
theorem kleinPhysicalSupport_convex_center (p q z : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    z ∈ segment ℝ p q ↔ ∃ c > 0, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t = 1 ∧
      ∀ x, kleinPhysicalSupport z c x =
        s*kleinPhysicalSupport p a x+t*kleinPhysicalSupport q b x := by
  constructor
  · rintro ⟨s,t,hs,ht,hAdd,hZ⟩
    let K := s/a+t/b
    have hK : 0 < K := by
      have hnon := div_nonneg ht hb.le
      rcases hs.eq_or_lt with hzero | hpos
      · have hT : 0 < t := by linarith only [hAdd,hzero]
        exact add_pos_of_nonneg_of_pos (div_nonneg hs ha.le) (div_pos hT hb)
      · exact add_pos_of_pos_of_nonneg (div_pos hpos ha) hnon
    let s' := (s/a)/K
    let t' := (t/b)/K
    have hs' : s'*a = s/K := by dsimp only [s']; field_simp [ha.ne',hK.ne']
    have ht' : t'*b = t/K := by dsimp only [t']; field_simp [hb.ne',hK.ne']
    refine ⟨1/K,one_div_pos.mpr hK,s',t',
      div_nonneg (div_nonneg hs ha.le) hK.le,div_nonneg (div_nonneg ht hb.le) hK.le,?_,?_⟩
    · exact (add_div _ _ _).symm.trans (div_self hK.ne')
    · apply (kleinPhysicalSupport_eq_combination_iff p q z a b (1/K) s' t').mpr
      rw [hs',ht']
      refine ⟨by rw [←add_div,hAdd],?_⟩
      simp only [←hZ,smul_add,smul_smul,one_div,inv_mul_eq_div]
  · rintro ⟨c,hc,s,t,hs,ht,_,h⟩
    obtain ⟨hSum,hZ⟩ := (kleinPhysicalSupport_eq_combination_iff p q z a b c s t).mp h
    refine ⟨s*a/c,t*b/c,div_nonneg (mul_nonneg hs ha.le) hc.le,
      div_nonneg (mul_nonneg ht hb.le) hc.le,?_,?_⟩
    · rw [←add_div,←hSum,div_self hc.ne']
    · calc
        _ = c⁻¹ • ((s*a) • p+(t*b) • q) := by
          simp only [smul_add,smul_smul,inv_mul_eq_div]
        _ = z := by rw [←hZ,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

/-- Read the center of the actual atlas plane in the fixed Klein chart. -/
def finiteOriginKleinDualCenter (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) : ℂ :=
  let P := finiteOriginKleinAtlasPlane t R a
  ⟨(P 0-P 1)/P 0,(P 0-P Complex.I)/P 0⟩

private theorem finiteOriginKleinDualCenter_of_plane (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group)
    (p : ℂ) (c : ℝ) (hc : 0 < c)
    (hP : finiteOriginKleinAtlasPlane t R a = kleinPhysicalSupport p c) :
    finiteOriginKleinAtlasPlane t R a 0 = c ∧ finiteOriginKleinDualCenter t R a = p := by
  have h₀ : finiteOriginKleinAtlasPlane t R a 0 = c := by
    rw [hP,kleinPhysicalSupport_eq_coordinates]
    simp
  refine ⟨h₀,?_⟩
  unfold finiteOriginKleinDualCenter
  apply Complex.ext
  · change (_-finiteOriginKleinAtlasPlane t R a 1)/_ = p.re
    rw [h₀,hP,kleinPhysicalSupport_eq_coordinates]
    simp only [Complex.one_re,Complex.one_im,mul_one,mul_zero,add_zero]
    apply (div_eq_iff hc.ne').mpr
    ring
  · change (_-finiteOriginKleinAtlasPlane t R a Complex.I)/_ = p.im
    rw [h₀,hP,kleinPhysicalSupport_eq_coordinates]
    simp only [Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add]
    apply (div_eq_iff hc.ne').mpr
    ring

/-- The original lifted atlas plane is its positive physical support
evaluated at the actual cubic or folded center. -/
theorem actual_finite_atlas_plane_eq_dual_support (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) :
    let P := finiteOriginKleinAtlasPlane t R a
    let p := finiteOriginKleinDualCenter t R a
    0 < P 0 ∧ P = kleinPhysicalSupport p (P 0) ∧
    match vertexAngles (.inl t.val) a.1 with
    | none => p = finiteOriginKleinTileCorner t R a 2
    | some ab =>
        let ρ := Real.sin ab.1/Real.sin (ab.1+ab.2)
        ∃ y : ℍ, y.re = ρ*Real.cos ab.2 ∧ y.im = ρ*Real.sin ab.2 ∧
          p = klein (((a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1) • y) := by
  intro P p
  rcases a with ⟨v,d⟩
  let a := (v,d)
  cases hV : vertexAngles (.inl t.val) v with
  | none =>
    let i := R.leafLabels.symm ⟨v,hV⟩
    have hI : (R.leafLabels i).val = v :=
      congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨v,hV⟩)
    obtain ⟨c,hc,hP⟩ := actual_finite_folded_tile_plane_eq_ideal_support t R i d
    change finiteOriginKleinAtlasPlane t R ((R.leafLabels i).val,d) =
      kleinPhysicalSupport (finiteOriginKleinTileCorner t R ((R.leafLabels i).val,d) 2) c at hP
    rw [hI] at hP
    obtain ⟨h₀,hC⟩ := finiteOriginKleinDualCenter_of_plane t R a _ c hc hP
    change P 0 = c at h₀
    refine ⟨by rwa [h₀],?_,hC⟩
    calc
      P = kleinPhysicalSupport (finiteOriginKleinTileCorner t R a 2) c := hP
      _ = kleinPhysicalSupport p (P 0) := by rw [h₀,show p = finiteOriginKleinTileCorner t R a 2 from hC]
  | some ab =>
    let S := finiteOriginKleinChart t R v
    let B := (d:SL(2,ℝ))*S
    obtain ⟨y,hyR,hyI,hh,hP⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV S
      (finiteOriginKleinChart_mk t R v) d
    rw [originKleinSupportPlane_eq_physical] at hP
    have hpos : 0 < (kleinDenom (B • y)/(B • y).im)/_ :=
      div_pos (div_pos (kleinDenom_pos _) (UpperHalfPlane.im_pos _)) hh
    obtain ⟨h₀,hC⟩ := finiteOriginKleinDualCenter_of_plane t R a _ _ hpos hP
    have hScale : P 0 = _ := h₀
    refine ⟨by rwa [hScale],?_,y,hyR,hyI,hC⟩
    rw [show p = klein (B • y) from hC,hScale]
    exact hP

end WP.V5.Brownian.BC
