import Papers.WP.Proof.Analysis.Painleve.CCH.NativeNote9GraphGeometry

/-! The actual negative principal roots on the compact-time reversegraph deformation. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNote9Graph
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeContourVariation PainleveNativeExpandedLower
open scoped Topology

def note9Root (i : Fin 6) (s : ℂ) (l p : ℝ) : ℂ := -sqrt (nativeCubic (note9Point i l p) s)
def note9PointP (i : Fin 6) (l : ℝ) : ℂ :=
  ((note9X i.succ - note9X i.castSucc : ℝ) : ℂ) +
    I * (contourWeight l : ℂ) * ((note9Y i.succ - note9Y i.castSucc : ℝ) : ℂ)
def note9PointL (i : Fin 6) (l p : ℝ) : ℂ :=
  I * (expandedWeightVelocity l : ℂ) * (note9Height i p : ℂ)
def note9PointLP (i : Fin 6) (l : ℝ) : ℂ :=
  I * (expandedWeightVelocity l : ℂ) * ((note9Y i.succ - note9Y i.castSucc : ℝ) : ℂ)

lemma note9_coordinate_jets (i : Fin 6) (l p : ℝ) :
    HasDerivAt (fun y => note9Point i y p) (note9PointL i l p) l ∧
      HasDerivAt (note9Point i l) (note9PointP i l) p ∧
      HasDerivAt (note9PointP i) (note9PointLP i l) l ∧
      HasDerivAt (note9PointL i l) (note9PointLP i l) p := by
  have hw := (expandedWeight_hasDerivAt l).ofReal_comp
  have hx := (((hasDerivAt_id p).const_mul (note9X i.succ - note9X i.castSucc)).const_add
    (note9X i.castSucc)).ofReal_comp
  have hy := (((hasDerivAt_id p).const_mul (note9Y i.succ - note9Y i.castSucc)).const_add
    (note9Y i.castSucc)).ofReal_comp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hw.const_mul I).mul_const (note9Height i p : ℂ)).const_add (note9Real i p : ℂ)
  · convert hx.add (hy.const_mul (I * (contourWeight l : ℂ))) using 1
    · rfl
    · simp [note9PointP]
  · exact ((hw.const_mul I).mul_const
      ((note9Y i.succ - note9Y i.castSucc : ℝ) : ℂ)).const_add
        ((note9X i.succ - note9X i.castSucc : ℝ) : ℂ)
  · convert hy.const_mul (I * (expandedWeightVelocity l : ℂ)) using 1
    · rfl
    · simp [note9PointLP]

lemma note9Root_square (i : Fin 6) (s : ℂ) (l p : ℝ) :
    note9Root i s l p ^ 2 = nativeCubic (note9Point i l p) s := by
  rw [note9Root, neg_sq, lowerSqrt_square]

lemma note9Root_ne_zero (i : Fin 6) {s : ℂ} (hs : s ∈ lowerContourDomain) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : note9Root i s l p ≠ 0 := by
  intro he
  have hh := congrArg Complex.im (note9Root_square i s l p)
  rw [he, zero_pow (by norm_num), zero_im] at hh
  linarith [note9Point_cubic_im_pos i hs l hp]

lemma note9Root_continuousOn (i : Fin 6) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    ContinuousOn (fun v : ℝ × ℝ => note9Root i s v.1 v.2) (univ ×ˢ Icc 0 1) := by
  have hP : Continuous (fun v : ℝ × ℝ => nativeCubic (note9Point i v.1 v.2) s) := by
    unfold nativeCubic note9Point note9Real note9Height contourWeight
    fun_prop
  exact (Complex.continuousOn_sqrt.comp hP.continuousOn
    (fun v hv => Or.inr (note9Point_cubic_im_pos i hs v.1 hv.2).ne')).neg

lemma note9Root_L_hasDerivAt (i : Fin 6) {s : ℂ} (hs : s ∈ lowerContourDomain) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => note9Root i s y p)
      ((note9Point i l p ^ 2 + 2 * note9Point i l p) * note9PointL i l p /
        (2 * note9Root i s l p)) l := by
  have hu := (note9_coordinate_jets i l p).1
  have hd : DifferentiableAt ℝ (fun y => nativeCubic (note9Point i y p) s) l :=
    (((hu.differentiableAt.pow 3).div_const 3).add
      (hu.differentiableAt.pow 2)).add_const s
  have hsq : DifferentiableAt ℝ Complex.sqrt (nativeCubic (note9Point i l p) s) :=
    (Complex.differentiableAt_sqrt
      (Or.inr (note9Point_cubic_im_pos i hs l hp).ne')).restrictScalars ℝ
  have hr : DifferentiableAt ℝ (fun y => note9Root i s y p) l := by
    convert (hsq.comp l (f := fun y => nativeCubic (note9Point i y p) s) hd).neg
      using 1
    rfl
  exact actualRoot_hasDerivAt_of_square (u := fun y => note9Point i y p)
    (r := fun y => note9Root i s y p) (s := s) (x := l) hu hr
      (note9Root_ne_zero i hs l hp) (fun y => note9Root_square i s y p)

lemma note9Root_P_hasDerivAt (i : Fin 6) {s : ℂ} (hs : s ∈ lowerContourDomain) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (note9Root i s l)
      ((note9Point i l p ^ 2 + 2 * note9Point i l p) * note9PointP i l /
        (2 * note9Root i s l p)) p := by
  have hu := (note9_coordinate_jets i l p).2.1
  have hd : DifferentiableAt ℝ (fun y => nativeCubic (note9Point i l y) s) p :=
    (((hu.differentiableAt.pow 3).div_const 3).add
      (hu.differentiableAt.pow 2)).add_const s
  have hsq : DifferentiableAt ℝ Complex.sqrt (nativeCubic (note9Point i l p) s) :=
    (Complex.differentiableAt_sqrt
      (Or.inr (note9Point_cubic_im_pos i hs l hp).ne')).restrictScalars ℝ
  have hr : DifferentiableAt ℝ (note9Root i s l) p := by
    convert (hsq.comp p (f := fun y => nativeCubic (note9Point i l y) s) hd).neg
      using 1
    rfl
  exact actualRoot_hasDerivAt_of_square (u := note9Point i l) (r := note9Root i s l)
    (s := s) (x := p) hu hr (note9Root_ne_zero i hs l hp) (fun y => note9Root_square i s l y)

def note9RootL (i : Fin 6) (s : ℂ) (l p : ℝ) : ℂ :=
  (note9Point i l p ^ 2 + 2 * note9Point i l p) * note9PointL i l p / (2 * note9Root i s l p)
def note9RootP (i : Fin 6) (s : ℂ) (l p : ℝ) : ℂ :=
  (note9Point i l p ^ 2 + 2 * note9Point i l p) * note9PointP i l / (2 * note9Root i s l p)
def note9Form (reciprocal : Bool) (i : Fin 6) (s : ℂ) (l p : ℝ) : ℂ :=
  if reciprocal then note9PointP i l / note9Root i s l p else note9Root i s l p * note9PointP i l
def note9FormL (reciprocal : Bool) (i : Fin 6) (s : ℂ) (l p : ℝ) : ℂ :=
  if reciprocal then (note9PointLP i l * note9Root i s l p -
    note9PointP i l * note9RootL i s l p) / note9Root i s l p ^ 2
  else note9RootL i s l p * note9PointP i l + note9Root i s l p * note9PointLP i l
def note9Flux (reciprocal : Bool) (i : Fin 6) (s : ℂ) (l p : ℝ) : ℂ :=
  if reciprocal then note9PointL i l p / note9Root i s l p
  else note9Root i s l p * note9PointL i l p

lemma note9Form_L_hasDerivAt (reciprocal : Bool) (i : Fin 6) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (l : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => note9Form reciprocal i s y p) (note9FormL reciprocal i s l p) l := by
  have hr := note9Root_L_hasDerivAt i hs l hp
  have hP := (note9_coordinate_jets i l p).2.2.1
  cases reciprocal
  · exact hr.mul hP
  · exact hP.div hr (note9Root_ne_zero i hs l hp)

lemma note9Flux_P_hasDerivAt (reciprocal : Bool) (i : Fin 6) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (l : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (note9Flux reciprocal i s l) (note9FormL reciprocal i s l p) p := by
  have hn := note9Root_ne_zero i hs l hp
  have hc := square_tangent_flux_coefficients (r := note9Root i s l p)
    (rl := note9RootL i s l p) (rp := note9RootP i s l p)
    (ul := note9PointL i l p) (up := note9PointP i l) (v := note9PointLP i l)
    (q := note9Point i l p ^ 2 + 2 * note9Point i l p) hn
    (by dsimp [note9RootL]; field_simp [hn]) (by dsimp [note9RootP]; field_simp [hn])
  have hr := note9Root_P_hasDerivAt i hs l hp
  have hL := (note9_coordinate_jets i l p).2.2.2
  cases reciprocal
  · convert hr.mul hL using 1
    · rfl
    · exact hc.1
  · convert hL.div hr hn using 1
    · rfl
    · exact hc.2

lemma note9Forms_continuousOn (reciprocal : Bool) (i : Fin 6) {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    ContinuousOn (fun v : ℝ × ℝ => note9Form reciprocal i s v.1 v.2) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun v : ℝ × ℝ => note9FormL reciprocal i s v.1 v.2) (univ ×ˢ Icc 0 1) := by
  have hR := note9Root_continuousOn i hs
  have hU : Continuous (fun v : ℝ × ℝ => note9Point i v.1 v.2) := by
    unfold note9Point note9Real note9Height contourWeight
    fun_prop
  have hP : Continuous (fun v : ℝ × ℝ => note9PointP i v.1) := by
    unfold note9PointP contourWeight
    fun_prop
  have hL : Continuous (fun v : ℝ × ℝ => note9PointL i v.1 v.2) := by
    unfold note9PointL note9Height expandedWeightVelocity
    fun_prop
  have hM : Continuous (fun v : ℝ × ℝ => note9PointLP i v.1) := by
    unfold note9PointLP expandedWeightVelocity
    fun_prop
  have hD : ContinuousOn (fun v : ℝ × ℝ => note9RootL i s v.1 v.2) (univ ×ˢ Icc 0 1) :=
    (((hU.continuousOn.pow 2).add (hU.continuousOn.const_mul 2)).mul hL.continuousOn).div
      (hR.const_mul 2) (fun v hv => mul_ne_zero (by norm_num) (note9Root_ne_zero i hs v.1 hv.2))
  cases reciprocal
  · exact ⟨hR.mul hP.continuousOn, (hD.mul hP.continuousOn).add (hR.mul hM.continuousOn)⟩
  · exact ⟨hP.continuousOn.div hR (fun v hv => note9Root_ne_zero i hs v.1 hv.2),
      ((hM.continuousOn.mul hR).sub (hP.continuousOn.mul hD)).div (hR.pow 2)
        (fun v hv => pow_ne_zero 2 (note9Root_ne_zero i hs v.1 hv.2))⟩

theorem note9_regular_point (i : Fin 6) {s : ℂ} (hs : s ∈ lowerContourDomain) (l : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (nativeWeierstrass s).toAffine.Nonsingular (note9Point i l p)
      (((Real.sqrt 3 : ℝ) : ℂ) * note9Root i s l p) :=
  lowerContour_regular_point _ _ _ (note9Root_square i s l p) (note9Root_ne_zero i hs l hp)

end WP.Analysis.PainleveNativeNote9Graph
