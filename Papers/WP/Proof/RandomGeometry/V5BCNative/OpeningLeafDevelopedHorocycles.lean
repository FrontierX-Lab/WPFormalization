import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningGeometricHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginLevelDictionary.Scale

/-! The developed neighbour of the root leaf and its three actual origin
horocycles in the original BC atlas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Brownian.BC.Geometry SideDevelopment Common CoefficientRoot

private theorem root_adjacent_valid (t : FiniteTree) : ValidAddress (.inl t) [] := by
  simp [ValidAddress,trace]

/-- The vertex sharing the old folded leaf's lower geodesic. Its angle
pair is taken from the same actual tree coordinate. -/
def oldOpeningAdjacentVertex (t : FiniteTree) : Vertex (.inl t) :=
  addressVertex (.inl t) [] (root_adjacent_valid t)

theorem old_opening_adjacent_vertex_angles (t : FiniteTree) (hN : 2 ≤ t.1.numLeaves) :
    vertexAngles (.inl t) (oldOpeningAdjacentVertex t) = some (openingHeadAngles t) := by
  obtain ⟨s,x⟩ := t
  cases s with
  | nil => contradiction
  | node u l r => cases u; rfl

private theorem old_opening_adjacent_vertex_centre (t : FiniteTree) (hN : 2 ≤ t.1.numLeaves)
    (h₁ : 0 < Real.sin (openingHeadAngles t).1) (h₂ : 0 < Real.sin (openingHeadAngles t).2)
    (h₃ : 0 < Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)) :
    vertexCentre (.inl t) (oldOpeningAdjacentVertex t) 0 =
      Real.log (Real.sin (openingHeadAngles t).1 / Real.sin (openingHeadAngles t).2) := by
  let a := (openingHeadAngles t).1
  let b := (openingHeadAngles t).2
  have h0 : incomingLambda (.inl t) (oldOpeningAdjacentVertex t) = 1 := by
    simp [incomingLambda,incomingLabel,oldOpeningAdjacentVertex,addressVertex,trace]
  unfold vertexCentre vertexLambdas
  rw [old_opening_adjacent_vertex_angles t hN,h0]
  simp only [sideCentre,horocycleData,ite_true,mul_one,one_mul]
  change (Real.log (Real.sqrt 2 * (Real.sin a / Real.sin (a+b)) /
      (Real.sin b / Real.sin (a+b))) -
    Real.log (Real.sqrt 2 * (Real.sin b / Real.sin (a+b)) /
      (Real.sin a / Real.sin (a+b)))) / 2 = Real.log (Real.sin a / Real.sin b)
  have e₁ : Real.sqrt 2 * (Real.sin a / Real.sin (a+b)) /
      (Real.sin b / Real.sin (a+b)) = Real.sqrt 2 * (Real.sin a / Real.sin b) := by
    field_simp [show Real.sin b ≠ 0 from h₂.ne',show Real.sin (a+b) ≠ 0 from h₃.ne']
  have e₂ : Real.sqrt 2 * (Real.sin b / Real.sin (a+b)) /
      (Real.sin a / Real.sin (a+b)) = Real.sqrt 2 * (Real.sin b / Real.sin a) := by
    field_simp [show Real.sin a ≠ 0 from h₁.ne',show Real.sin (a+b) ≠ 0 from h₃.ne']
  rw [e₁,e₂,Real.log_mul (by positivity) (div_ne_zero h₁.ne' h₂.ne'),
    Real.log_mul (by positivity) (div_ne_zero h₂.ne' h₁.ne'),
    Real.log_div h₁.ne' h₂.ne',Real.log_div h₂.ne' h₁.ne']
  ring

/-- The first adjacent triangle is located using the given actual atlas,
in the unit-period frame of the original root cusp. -/
theorem old_opening_adjacent_chart (t : FiniteTree) (R : FiniteRealization t)
    (hN : 2 ≤ t.1.numLeaves) (h₁ : 0 < Real.sin (openingHeadAngles t).1)
    (h₂ : 0 < Real.sin (openingHeadAngles t).2)
    (h₃ : 0 < Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)) :
    R.geometry.atlas.chart (oldOpeningAdjacentVertex t) = developingStep 0 0
      (Real.log (Real.sin (openingHeadAngles t).1 / Real.sin (openingHeadAngles t).2)) := by
  have hJoin : AdjacentSides (.inl t) (rootVertex _) 0 (oldOpeningAdjacentVertex t) 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  rw [chart_step _ _ _ _ _ hJoin,R.geometry.atlas.root_chart,one_mul]
  change developingStep 0 0 (0 + vertexCentre (.inl t) (oldOpeningAdjacentVertex t) 0) = _
  rw [zero_add,old_opening_adjacent_vertex_centre t hN h₁ h₂ h₃]


private def oldAdjacentReverseMatrix (c : ℝ) : SL(2,ℝ) :=
  ⟨!![Real.exp (c/2),-Real.exp (c/2);
      Real.exp (c/2)+Real.exp (-c/2),-Real.exp (c/2)],by
    simp only [Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h : Real.exp (c/2)*Real.exp (-c/2) = 1 := by
      rw [←Real.exp_add,show c/2 + -c/2 = 0 by ring,Real.exp_zero]
    nlinarith [h]⟩

private theorem old_developing_step_zero_inverse (c : ℝ) :
    (developingStep 0 0 c)⁻¹ = (QuotientGroup.mk (oldAdjacentReverseMatrix c) : PSL2) := by
  let S : SL(2,ℝ) := ⟨!![1,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
  have hs : (sideFrameSL 0)⁻¹ = S := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (!![0,1;-1,1] * !![1,-1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have hm : sideFrameSL 0 * reversalSL c * S = oldAdjacentReverseMatrix c := by
    apply Subtype.ext
    change (!![0,1;-1,1] * !![0,-Real.exp (-c/2);Real.exp (c/2),0] * !![1,-1;1,0] :
      Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp (c/2),-Real.exp (c/2);Real.exp (c/2)+Real.exp (-c/2),-Real.exp (c/2)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  rw [developingStep,inv_inv,seamMap,sideFrame,reversal,←QuotientGroup.mk_inv,
    ←QuotientGroup.mk_mul,←QuotientGroup.mk_mul,hs,hm]

/-- The inverse of the genuine adjacent chart rescales Euclidean height
exactly by its real boundary denominator. This reads the local adjacent
origin horocycle in the same old root frame. -/
theorem old_opening_adjacent_inverse_height (c : ℝ) (z : ℍ) :
    (((developingStep 0 0 c)⁻¹) • z).im =
      z.im / (((Real.exp (c/2)+Real.exp (-c/2))*z.re-Real.exp (c/2))^2+
        ((Real.exp (c/2)+Real.exp (-c/2))*z.im)^2) := by
  rw [old_developing_step_zero_inverse c]
  let A := oldAdjacentReverseMatrix c
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  change (M • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |A.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom M z) = _
  rw [A.property,abs_one,one_mul]
  congr 1
  have he : UpperHalfPlane.denom M z =
      ((Real.exp (c/2)+Real.exp (-c/2):ℝ):ℂ)*(z:ℂ) - (Real.exp (c/2):ℝ) := by
    change ((A 1 0 : ℝ):ℂ)*(z:ℂ)+((A 1 1 : ℝ):ℂ) = _
    simp only [A,oldAdjacentReverseMatrix,Matrix.SpecialLinearGroup.coe_mk,Matrix.of_apply,
      Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one,Complex.ofReal_neg,sub_eq_add_neg]
  rw [he,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.sub_im,Complex.mul_im,UpperHalfPlane.re,UpperHalfPlane.im]
  ring

private theorem oldOpening_sin_sum_forms (a b : ℝ) (p q : ℝ) (hp : p = (a+b)/2) (hq : q = (a-b)/2) :
    Real.sin a + Real.sin b = 2 * Real.sin p * Real.cos q ∧
    Real.sin a - Real.sin b = 2 * Real.cos p * Real.sin q ∧
    Real.sin (a+b) = 2 * Real.sin p * Real.cos p := by
  have ha : a = p + q := by rw [hp,hq]; ring
  have hb : b = p - q := by rw [hp,hq]; ring
  have hab : a+b = 2*p := by rw [hp]; ring
  refine ⟨?_,?_,?_⟩
  · rw [ha,hb,Real.sin_add,Real.sin_sub]; ring
  · rw [ha,hb,Real.sin_add,Real.sin_sub]; ring
  · rw [hab,Real.sin_two_mul]

/-- For the three origin horocycles with centers 0, 1 and the developed
adjacent ideal endpoint, the physically relevant squared distance ratios
agree precisely at the finite vertex encoded by the exit angle. The third
diameter is relative to the common diameter of the first two. -/
theorem old_opening_local_three_circle_height (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < Real.pi) :
    let u := Real.sin a
    let v := Real.sin b
    let s := Real.sin (a+b)
    let r := u/(u+v)
    let d := (s/(u+v))^2
    let h := Real.tan ((Real.pi-(a+b))/2)/2
    0 < h ∧ d < 1 ∧ ∀ y : ℝ, 0 < y →
      (d * (y^2+(1/2:ℝ)^2) = y^2+(1/2-r)^2 ↔ y = h) := by
  let p := (a+b)/2
  let q := (a-b)/2
  let u := Real.sin a
  let v := Real.sin b
  let s := Real.sin (a+b)
  let r := u/(u+v)
  let d := (s/(u+v))^2
  let h := Real.tan ((Real.pi-(a+b))/2)/2
  have hu : 0 < u := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hv : 0 < v := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₂ : p < Real.pi/2 := by dsimp [p]; linarith
  have hSp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have hCp : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hp₂⟩
  have hCq : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo (by
    change -(Real.pi/2) < q ∧ q < Real.pi/2
    dsimp [q]
    constructor <;> linarith)
  obtain ⟨hsum,hdiff,hdouble⟩ := oldOpening_sin_sum_forms a b p q rfl rfl
  change u+v = 2*Real.sin p*Real.cos q at hsum
  change u-v = 2*Real.cos p*Real.sin q at hdiff
  change s = 2*Real.sin p*Real.cos p at hdouble
  have hTan : h = Real.cos p / (2*Real.sin p) := by
    dsimp [h]
    rw [show (Real.pi-(a+b))/2 = Real.pi/2-p by dsimp [p]; ring,
      Real.tan_pi_div_two_sub,Real.tan_eq_sin_div_cos,
      inv_div]
    ring
  have hh : 0 < h := by rw [hTan]; positivity
  have hpTrig := Real.sin_sq_add_cos_sq p
  have hqTrig := Real.sin_sq_add_cos_sq q
  have hPos : 0 < (u+v)^2 - (u-v)^2 := by nlinarith [mul_pos hu hv]
  have hCGap : Real.cos p ^ 2 < Real.cos q ^ 2 := by
    have hAux : 0 < Real.sin p ^ 2 * Real.cos q ^ 2 - Real.cos p ^ 2 * Real.sin q ^ 2 := by
      have he : (u+v)^2-(u-v)^2 =
          4*(Real.sin p ^ 2 * Real.cos q ^ 2 - Real.cos p ^ 2 * Real.sin q ^ 2) := by
        rw [hsum,hdiff]; ring
      linarith [he]
    nlinarith [congrArg (fun z : ℝ => z * Real.cos q ^ 2) hpTrig,
      congrArg (fun z : ℝ => z * Real.cos p ^ 2) hqTrig]
  have hDom : d < 1 := by
    dsimp [d]
    rw [div_pow]
    apply (div_lt_iff₀ (sq_pos_of_pos (add_pos hu hv))).mpr
    rw [one_mul,hdouble,hsum]
    nlinarith [mul_pos (sq_pos_of_pos hSp) (sub_pos.mpr hCGap)]
  have hEq : d*(h^2+(1/2:ℝ)^2) = h^2+(1/2-r)^2 := by
    have hR : 1/2-r = -(u-v)/(2*(u+v)) := by
      dsimp [r]
      field_simp [(add_pos hu hv).ne']
      ring
    rw [hR,hTan,show d = (s/(u+v))^2 from rfl,hsum,hdiff,hdouble]
    field_simp [hSp.ne',hCq.ne']
    nlinarith [congrArg (fun z : ℝ => z * Real.cos p ^ 2) hpTrig,
      congrArg (fun z : ℝ => z * Real.cos p ^ 2) hqTrig]
  change 0 < h ∧ d < 1 ∧ _
  refine ⟨hh,hDom,?_⟩
  intro y hy
  constructor
  · intro he
    have hp : (1-d)*(y^2-h^2) = 0 := by nlinarith
    have hsq : y^2 = h^2 := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_pos.mpr hDom).ne')
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq |>.resolve_right (by linarith)
  · intro he
    rwa [he]


private theorem old_opening_adjacent_scaled_horocycle_height (t : FiniteTree)
    (hN : 2 ≤ t.1.numLeaves) (scale : ℝ) (hScale : 0 < scale)
    (hS : 0 < Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)) :
    (horocycleData (fun j => scale * vertexLambdas (.inl t) (oldOpeningAdjacentVertex t) j)).2.2 =
      scale * (Real.sin (openingHeadAngles t).1 * Real.sin (openingHeadAngles t).2) /
        (Real.sqrt 2 * Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)^2) := by
  let a := (openingHeadAngles t).1
  let b := (openingHeadAngles t).2
  have h0 : incomingLambda (.inl t) (oldOpeningAdjacentVertex t) = 1 := by
    simp [incomingLambda,incomingLabel,oldOpeningAdjacentVertex,addressVertex,trace]
  unfold horocycleData vertexLambdas
  rw [old_opening_adjacent_vertex_angles t hN,h0]
  change (scale * (1*Real.sin a/Real.sin (a+b))) * (scale * (1*Real.sin b/Real.sin (a+b))) /
    (Real.sqrt 2 * (scale*1)) = scale * (Real.sin a * Real.sin b) / (Real.sqrt 2 * Real.sin (a+b)^2)
  have hS' : Real.sin (a+b) ≠ 0 := hS.ne'
  field_simp [hScale.ne',hS',(Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2)).ne']

private theorem old_opening_adjacent_denominator_coefficients (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let c := Real.log (u/v)
    let A := Real.exp (c/2)
    let B := Real.exp (-c/2)
    A/(A+B) = u/(u+v) ∧ (A+B)^2 = (u+v)^2/(u*v) := by
  let c := Real.log (u/v)
  let A := Real.exp (c/2)
  let B := Real.exp (-c/2)
  change A/(A+B) = u/(u+v) ∧ (A+B)^2 = (u+v)^2/(u*v)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hCa : A^2 = u/v := by
    dsimp [A]
    rw [pow_two,←Real.exp_add,show c/2+c/2 = c by ring]
    exact Real.exp_log (div_pos hu hv)
  have hAB : A * B = 1 := by
    dsimp [A,B]
    rw [← Real.exp_add,show c/2 + -c/2 = 0 by ring,Real.exp_zero]
  have hwa : A^2*v = u := (eq_div_iff hv.ne').mp hCa
  have hwb : B * u = A * v := by
    rw [←hwa,pow_two]
    calc
      B*(A*A*v) = (A*B)*(A*v) := by ring
      _ = A*v := by rw [hAB,one_mul]
  have hF : A/(A+B) = u/(u+v) := by
    apply (div_eq_div_iff (add_pos hA hB).ne' (add_pos hu hv).ne').mpr
    nlinarith
  refine ⟨hF,?_⟩
  apply (eq_div_iff (mul_pos hu hv).ne').mpr
  have h1 : (A+B)*u = A*(u+v) := by nlinarith
  have h2 : (A+B)*v = B*(u+v) := by nlinarith
  calc
    (A+B)^2*(u*v) = ((A+B)*u)*((A+B)*v) := by ring
    _ = (A*(u+v))*(B*(u+v)) := by rw [h1,h2]
    _ = (A*B)*(u+v)^2 := by ring
    _ = (u+v)^2 := by rw [hAB,one_mul]

/-- In the developed frame of the original folded leaf, the adjacent
triangle's genuine horizontal origin-horocycle ratio has center
`sin α / (sin α + sin β)` and the precise relative diameter. -/
theorem old_opening_actual_adjacent_origin_horocycle (t : FiniteTree) (R : FiniteRealization t)
    (hN : 2 ≤ t.1.numLeaves) (scale : ℝ) (hScale : 0 < scale)
    (h₁ : 0 < Real.sin (openingHeadAngles t).1) (h₂ : 0 < Real.sin (openingHeadAngles t).2)
    (h₃ : 0 < Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)) (z : ℍ) :
    let u := Real.sin (openingHeadAngles t).1
    let v := Real.sin (openingHeadAngles t).2
    let s := Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)
    let r := u/(u+v)
    let D := Real.sqrt 2 / scale
    let V := oldOpeningAdjacentVertex t
    let H := (horocycleData (fun j => scale * vertexLambdas (.inl t) V j)).2.2
    H / (((R.geometry.atlas.chart V)⁻¹) • z).im =
      ((z.re-r)^2+z.im^2) / (D * (s/(u+v))^2 * z.im) := by
  let u := Real.sin (openingHeadAngles t).1
  let v := Real.sin (openingHeadAngles t).2
  let s := Real.sin ((openingHeadAngles t).1 + (openingHeadAngles t).2)
  let r := u/(u+v)
  let D := Real.sqrt 2 / scale
  let V := oldOpeningAdjacentVertex t
  let H := (horocycleData (fun j => scale * vertexLambdas (.inl t) V j)).2.2
  let c := Real.log (u/v)
  let A := Real.exp (c/2)
  let B := Real.exp (-c/2)
  let C := A+B
  have hC : 0 < C := by dsimp [C,A,B]; positivity
  have hr : A/C = r := (old_opening_adjacent_denominator_coefficients u v h₁ h₂).1
  have hc : C^2 = (u+v)^2/(u*v) :=
    (old_opening_adjacent_denominator_coefficients u v h₁ h₂).2
  have hNorm : (C*z.re-A)^2+(C*z.im)^2 = C^2*((z.re-r)^2+z.im^2) := by
    have hA : C*r = A := by rw [←hr]; field_simp [hC.ne']
    rw [←hA]
    ring
  have hH : H = scale * (u*v)/(Real.sqrt 2 * s^2) :=
    old_opening_adjacent_scaled_horocycle_height t hN scale hScale h₃
  have hProduct : H * C^2 = 1/(D * (s/(u+v))^2) := by
    rw [hH,hc]
    have hs : s ≠ 0 := h₃.ne'
    have hu : u ≠ 0 := h₁.ne'
    have hv : v ≠ 0 := h₂.ne'
    have hUv : u+v ≠ 0 := (add_pos h₁ h₂).ne'
    have hD : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2)).ne'
    dsimp [D]
    field_simp [hs,hu,hv,hUv,hD,hScale.ne']
  change H / (((R.geometry.atlas.chart V)⁻¹) • z).im = _
  rw [old_opening_adjacent_chart t R hN h₁ h₂ h₃,old_opening_adjacent_inverse_height]
  change H / (z.im / ((C*z.re-A)^2+(C*z.im)^2)) =
    ((z.re-r)^2+z.im^2) / (D * (s/(u+v))^2 * z.im)
  rw [hNorm,div_div_eq_mul_div,←mul_assoc,hProduct]
  ring


private theorem old_opening_strict_root_angles (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) :
    0 < (openingHeadAngles t.val).1 ∧ 0 < (openingHeadAngles t.val).2 ∧
      (openingHeadAngles t.val).1+(openingHeadAngles t.val).2 < Real.pi := by
  obtain ⟨⟨shape,coords⟩,ht⟩ := t
  cases shape with
  | nil => contradiction
  | node label l r =>
    cases label
    exact ⟨ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.2.1⟩

/-- The three actual origin-horocycle lifts obtained from the root and
its adjacent BC triangle single out this precise point in that very
developed frame. No claim about their order relative to other origin
lifts enters this local equality. -/
theorem old_opening_actual_three_origin_ratios (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let scale := finiteOriginScale t.val
    let V := oldOpeningAdjacentVertex t.val
    let H := (horocycleData (fun j => scale * vertexLambdas (.inl t.val) V j)).2.2
    let D := Real.sqrt 2 / scale
    let A := (z.re^2+z.im^2)/(D*z.im)
    let B := ((z.re-1)^2+z.im^2)/(D*z.im)
    let C := H / (((R.geometry.atlas.chart V)⁻¹) • z).im
    (A = B ∧ A = C) ↔ z.re = 1/2 ∧
      z.im = Real.tan ((Real.pi-((openingHeadAngles t.val).1+(openingHeadAngles t.val).2))/2)/2 := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let scale := finiteOriginScale t.val
  let V := oldOpeningAdjacentVertex t.val
  let H := (horocycleData (fun j => scale * vertexLambdas (.inl t.val) V j)).2.2
  let D := Real.sqrt 2 / scale
  let C := H / (((R.geometry.atlas.chart V)⁻¹) • z).im
  let a := (openingHeadAngles t.val).1
  let b := (openingHeadAngles t.val).2
  let u := Real.sin a
  let v := Real.sin b
  let s := Real.sin (a+b)
  let r := u/(u+v)
  let d := (s/(u+v))^2
  let h := Real.tan ((Real.pi-(a+b))/2)/2
  have hStrict : 0 < a ∧ 0 < b ∧ a+b < Real.pi := old_opening_strict_root_angles t hN
  obtain ⟨ha,hb,hab⟩ := hStrict
  have hu : 0 < u := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hv : 0 < v := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  have hd : 0 < d := sq_pos_of_pos (div_pos hs (add_pos hu hv))
  have hScale : 0 < scale := WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t
  have hD : 0 < D := by dsimp [D]; positivity
  have hOne : 0 < D*z.im := mul_pos hD z.im_pos
  have hTwo : 0 < D*d*z.im := mul_pos (mul_pos hD hd) z.im_pos
  have hC : C = ((z.re-r)^2+z.im^2)/(D*d*z.im) :=
    old_opening_actual_adjacent_origin_horocycle t.val R hN scale hScale hu hv hs z
  have hEqui := (old_opening_local_three_circle_height a b ha hb hab).2.2 z.im z.im_pos
  change ((z.re^2+z.im^2)/(D*z.im) = ((z.re-1)^2+z.im^2)/(D*z.im) ∧
    (z.re^2+z.im^2)/(D*z.im) = C) ↔ z.re=1/2 ∧ z.im=h
  rw [hC,div_left_inj' hOne.ne',div_eq_div_iff hOne.ne' hTwo.ne']
  have hx : z.re^2+z.im^2 = (z.re-1)^2+z.im^2 ↔ z.re = 1/2 := by
    constructor
    · intro h
      nlinarith
    · intro h
      rw [h]
      ring
  rw [hx]
  apply and_congr_right
  intro hX
  rw [hX]
  change _ ↔ z.im=h at hEqui
  refine Iff.trans ?_ hEqui
  rw [show D*d*z.im = d*(D*z.im) by ring,←mul_assoc]
  constructor
  · intro he
    have he' := mul_right_cancel₀ hOne.ne' he
    linarith only [he']
  · intro he
    exact congrArg (fun v : ℝ => v*(D*z.im)) (by linarith only [he])


private theorem old_developing_step_centre_zero_height (z : ℍ) :
    (developingStep 0 0 0 • z).im =
      z.im / ((2*z.re-1)^2+(2*z.im)^2) := by
  let M := oldAdjacentReverseMatrix 0
  have hM : M⁻¹ = -M := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (M.val * (-M.val)) = 1
    change (!![Real.exp (0/2),-Real.exp (0/2);Real.exp (0/2)+Real.exp (-0/2),-Real.exp (0/2)] *
      -!![Real.exp (0/2),-Real.exp (0/2);Real.exp (0/2)+Real.exp (-0/2),-Real.exp (0/2)] :
        Matrix (Fin 2) (Fin 2) ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have he := old_opening_adjacent_inverse_height 0 z
  rw [old_developing_step_zero_inverse] at he
  rw [←inv_inv (developingStep 0 0 0),old_developing_step_zero_inverse,← QuotientGroup.mk_inv]
  change (M⁻¹ • z).im = _
  have hNeg : ((-M) • z).im = (M • z).im :=
    congrArg UpperHalfPlane.im (UpperHalfPlane.neg_smul M z)
  rw [hM,hNeg]
  change (M • z).im = _ at he
  norm_num at he
  exact he

/-- Two lower ribs of the old fixed triply punctured cell. They are the
non-seam sides of its actual other folded triangle in the original frame. -/
def oldOpeningTriplyPuncturedRibs (t : FiniteTree) (R : FiniteRealization t) : Set ℍ :=
  (fun z : ℍ => R.geometry.atlas.chart (oldOpeningAdjacentVertex t) • z) ''
    (range (sidePoint 1) ∪ range (sidePoint 2))

/-- The exact height of the fixed degenerate cell is attained on the same
actual old developed side. In particular it is at most the fixed cutoff one. -/
theorem old_opening_triply_punctured_rib_height (t : FiniteTree) (R : FiniteRealization t)
    (hN : t.1.numLeaves = 1) :
    IsGreatest (UpperHalfPlane.im '' oldOpeningTriplyPuncturedRibs t R) (1/4:ℝ) := by
  have hJoin : AdjacentSides (.inl t) (rootVertex _) 0 (oldOpeningAdjacentVertex t) 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hAdj : vertexAngles (.inl t) (oldOpeningAdjacentVertex t) = none := by
    obtain ⟨s,x⟩ := t
    cases s with
    | nil => rfl
    | node u l r =>
      change l.numLeaves+r.numLeaves=1 at hN
      have ha := BinaryTree.numLeaves_eq_numNodes_succ l
      have hb := BinaryTree.numLeaves_eq_numNodes_succ r
      omega
  have hFrame : R.geometry.atlas.chart (oldOpeningAdjacentVertex t) = developingStep 0 0 0 := by
    rw [chart_step _ _ _ _ _ hJoin,R.geometry.atlas.root_chart,one_mul]
    change developingStep 0 0 (0+vertexCentre (.inl t) (oldOpeningAdjacentVertex t) 0) = _
    rw [vertexCentre,hAdj,add_zero]
  have hR₁ (r : ℝ) : (R.geometry.atlas.chart (oldOpeningAdjacentVertex t) • sidePoint 1 r).im =
      Real.exp r / (1+4*(Real.exp r)^2) := by
    rw [hFrame,old_developing_step_centre_zero_height]
    change (Real.exp r) / ((2*(1:ℝ)-1)^2+(2*Real.exp r)^2) = _
    ring
  have hR₂ (r : ℝ) : (R.geometry.atlas.chart (oldOpeningAdjacentVertex t) • sidePoint 2 r).im =
      Real.exp (-r) / (1+4*(Real.exp (-r))^2) := by
    rw [hFrame,old_developing_step_centre_zero_height]
    change (Real.exp (-r)) / ((2*(0:ℝ)-1)^2+(2*Real.exp (-r))^2) = _
    ring
  have hBound (y : ℝ) : y/(1+4*y^2) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (2*y-1)]
  constructor
  · refine ⟨R.geometry.atlas.chart (oldOpeningAdjacentVertex t) • sidePoint 1 (Real.log (1/2)),
      ⟨sidePoint 1 (Real.log (1/2)),Or.inl (mem_range_self _),rfl⟩,?_⟩
    rw [hR₁,Real.exp_log (by norm_num : (0:ℝ)<1/2)]
    norm_num
  · rintro _ ⟨z,⟨_,hh,rfl⟩,rfl⟩
    rcases hh with ⟨r,rfl⟩ | ⟨r,rfl⟩
    · rw [hR₁]
      exact hBound _
    · rw [hR₂]
      exact hBound _

end WP.V5.Brownian.BC.OpeningHead
