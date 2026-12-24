import Papers.WP.Proof.Geometry.CuspOpeningWedgeMeasure

/-! The finite corner angle and the actual two lower arcs of the normalized
leaf quadrilateral in Appendix O. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set
open scoped Classical

namespace WP.V5.CuspOpening

/-- The real center of the circle through the ideal vertex 0 and the
finite corner `1/2+ih`. Its radius is itself. -/
def lowerArcCenter (h : ℝ) : ℝ := h^2 + 1/4

/-- The actual closed lower-left arc, including its ideal endpoint. -/
def lowerLeafArc (h : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc 0 (1/2) ∧ 0 ≤ z.im ∧
    (z.re-lowerArcCenter h)^2+z.im^2 = lowerArcCenter h^2}

/-- The actual lower-right arc is the reflection in `re = 1/2`. -/
def lowerLeafArcRight (h : ℝ) : Set ℂ :=
  (fun z : ℂ => ⟨1-z.re,z.im⟩) '' lowerLeafArc h

/-- Exact upper height of the union of the two lower arcs. -/
def normalizedLeafHeight (h : ℝ) : ℝ :=
  if 1/2 ≤ lowerArcCenter h then h else lowerArcCenter h

theorem normalizedLeafHeight_measurable : Measurable normalizedLeafHeight := by
  have hc : Measurable lowerArcCenter := by unfold lowerArcCenter; fun_prop
  unfold normalizedLeafHeight
  exact Measurable.ite (measurableSet_le measurable_const hc) measurable_id hc

/-- The formula witnesses an actual maximum on the two physical lower
arcs. In the tall case the corner is the maximizer. In the short case the
circle's top is still part of the arc. -/
theorem normalized_leaf_height_isGreatest {h : ℝ} (hh : 0 ≤ h) :
    IsGreatest (Complex.im '' (lowerLeafArc h ∪ lowerLeafArcRight h)) (normalizedLeafHeight h) := by
  let c := lowerArcCenter h
  have hc : 0 < c := by dsimp [c,lowerArcCenter]; positivity
  have hcorner : (1/2-c)^2+h^2=c^2 := by dsimp [c,lowerArcCenter]; ring
  have hleft (z : ℂ) (hz : z ∈ lowerLeafArc h) : z.im ≤ normalizedLeafHeight h := by
    obtain ⟨hx,hy,hr⟩ := hz
    change (z.re-c)^2+z.im^2=c^2 at hr
    change z.im ≤ (if 1/2 ≤ c then h else c)
    by_cases hbig : 1/2 ≤ c
    · have hsq : (c-1/2)^2 ≤ (c-z.re)^2 :=
        (sq_le_sq₀ (sub_nonneg.mpr hbig) (sub_nonneg.mpr (hx.2.trans hbig))).mpr (by linarith [hx.2])
      have hyh : z.im ≤ h :=
        (sq_le_sq₀ hy hh).mp (by nlinarith only [hr,hcorner,hsq])
      simpa only [ite_eq_left hbig] using hyh
    · have hyc : z.im ≤ c :=
        (sq_le_sq₀ hy hc.le).mp (by nlinarith only [hr,sq_nonneg (z.re-c)])
      simpa only [ite_eq_right hbig] using hyc
  constructor
  · by_cases hbig : 1/2 ≤ c
    · refine ⟨⟨1/2,h⟩,Or.inl ?_,?_⟩
      · exact ⟨⟨by norm_num,le_rfl⟩,hh,hcorner⟩
      · change h = (if 1/2 ≤ c then h else c)
        rw [ite_eq_left hbig]
    · refine ⟨⟨c,c⟩,Or.inl ?_,?_⟩
      · refine ⟨⟨hc.le,le_of_not_ge hbig⟩,hc.le,?_⟩
        change (c-c)^2+c^2=c^2
        ring
      · change c = (if 1/2 ≤ c then h else c)
        rw [ite_eq_right hbig]
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz|⟨w,hw,rfl⟩
    · exact hleft z hz
    · exact hleft w hw

theorem normalized_leaf_height_le_envelope (h : ℝ) :
    normalizedLeafHeight h ≤ max h 1 := by
  let c := lowerArcCenter h
  change (if 1/2 ≤ c then h else c) ≤ _
  by_cases hc : 1/2 ≤ c
  · rw [ite_eq_left hc]
    exact le_max_left _ _
  · rw [ite_eq_right hc]
    exact (le_of_not_ge hc).trans (le_trans (by norm_num : (1/2:ℝ) ≤ 1) (le_max_right _ _))

/-- Tangent ray in the normalized left semicircle, oriented toward the
ideal endpoint. The upwards rail toward infinity has tangent `i`. -/
def lowerArcTangent (h : ℝ) : ℂ :=
  ⟨-h,1/2-lowerArcCenter h⟩

/-- This really is the tangent ray: the graph of the left semicircle
through the corner, with negative horizontal velocity, has this
derivative. -/
theorem lower_arc_has_tangent {h : ℝ} (hh : 0 < h) :
    let c := lowerArcCenter h
    let x (t : ℝ) := 1/2-h*t
    HasDerivAt (fun t : ℝ =>
      ((x t : ℝ) : ℂ) + (Real.sqrt (c^2-(x t-c)^2) : ℂ)*Complex.I) (lowerArcTangent h) 0 := by
  let c := lowerArcCenter h
  let x (t : ℝ) := 1/2-h*t
  let r (t : ℝ) := c^2-(x t-c)^2
  have hx : HasDerivAt x (-h) 0 := by
    have hd := (hasDerivAt_const (x:=0) (1/2:ℝ)).sub ((hasDerivAt_id (0:ℝ)).const_mul h)
    have he : (fun _ : ℝ => (1/2:ℝ)) - (fun y => h*id y) = x := rfl
    rw [he,mul_one,zero_sub] at hd
    exact hd
  have hx0 : x 0 = 1/2 := by simp [x]
  have h0 : r 0 = h^2 := by dsimp only [r,c,lowerArcCenter]; rw [hx0]; ring
  have hr : HasDerivAt r (2*(1/2-c)*h) 0 := by
    have hd := (hasDerivAt_const (x:=0) (c^2)).sub ((hx.sub_const c).pow 2)
    convert hd using 1
    simp only [hx0]
    ring
  have hsqrt : HasDerivAt (fun t => Real.sqrt (r t)) (1/2-c) 0 := by
    have hd := hr.sqrt (by rw [h0]; positivity : r 0 ≠ 0)
    rw [h0,Real.sqrt_sq hh.le] at hd
    convert hd using 1
    field_simp [hh.ne']
  have hxC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hx
  have hsC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsqrt
  have hd := hxC.add (hsC.mul_const Complex.I)
  have he : Complex.ofRealCLM (-h) + Complex.ofRealCLM (1/2-c) * Complex.I =
      lowerArcTangent h := by
    apply Complex.ext <;> simp [lowerArcTangent, c]
  rw [he] at hd
  exact hd

/-- The physical angle between the genuine lower tangent ray and the
vertical ray, in conformal upper-half-plane coordinates. -/
def normalizedLeafAngle (h : ℝ) : ℝ :=
  InnerProductGeometry.angle (lowerArcTangent h) Complex.I

theorem normalized_leaf_angle_cos (h : ℝ) :
    Real.cos (normalizedLeafAngle h) = (1/4-h^2)/(1/4+h^2) := by
  have hnorm : ‖lowerArcTangent h‖ = lowerArcCenter h := by
    have hc : 0 ≤ lowerArcCenter h := by unfold lowerArcCenter; positivity
    apply (sq_eq_sq₀ (norm_nonneg _) hc).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [lowerArcTangent,lowerArcCenter]
    ring
  have hinter : @inner ℝ ℂ _ (lowerArcTangent h) Complex.I = 1/2-lowerArcCenter h := by
    change ((Complex.I * star (lowerArcTangent h)).re) = _
    simp [Complex.mul_re,lowerArcTangent]
  rw [normalizedLeafAngle,InnerProductGeometry.cos_angle,Complex.norm_I,mul_one,hnorm,hinter]
  unfold lowerArcCenter
  congr 1 <;> ring

theorem normalized_leaf_angle_eq (h : ℝ) (hh : 0 ≤ h) :
    normalizedLeafAngle h = 2 * Real.arctan (2*h) := by
  have ht : 0 ≤ Real.arctan (2*h) := Real.arctan_nonneg.mpr (by positivity)
  have hti := Real.arctan_lt_pi_div_two (2*h)
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨by positivity,by linarith⟩
  rw [normalized_leaf_angle_cos,Real.cos_two_mul,Real.cos_arctan,div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The exact geometric corner height used in the probability estimate. -/
theorem normalized_leaf_height_from_angle (h : ℝ) (hh : 0 ≤ h) :
    Real.tan (normalizedLeafAngle h / 2) / 2 = h := by
  rw [normalized_leaf_angle_eq h hh,show (2:ℝ)*Real.arctan (2*h)/2=Real.arctan (2*h) by ring,
    Real.tan_arctan]
  ring

end WP.V5.CuspOpening
