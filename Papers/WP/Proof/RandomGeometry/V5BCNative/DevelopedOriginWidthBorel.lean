import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Centre
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLiftOrbit
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive

/-! The intrinsic sum of the actual finite origin horocycle pieces is Borel
on the strict input tree. The sum is taken over the literal code addresses. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped BigOperators UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC
open Common CodeCoordinates WP.V5.Brownian.BC.Geometry OpeningHead
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.CuspFourier

local instance instMeasurableSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
local instance instBorelSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization : BorelSpace SL(2, ℝ) := ⟨rfl⟩

private def originLengthData (q : ℝ × Option (ℝ × ℝ)) : ℝ :=
  let L := Real.exp (q.1 / 2)
  match q.2 with
  | none => foldedLeafOriginLength L
  | some ab => cubicOriginLength (fun j =>
    if j = 0 then L
    else if j = 1 then L * Real.sin ab.1 / Real.sin (ab.1 + ab.2)
    else L * Real.sin ab.2 / Real.sin (ab.1 + ab.2))

private theorem measurable_originLengthData : Measurable originLengthData := by
  apply measurable_prod_option
  · change Measurable (fun x : ℝ => foldedLeafOriginLength (Real.exp (x / 2)))
    unfold foldedLeafOriginLength
    fun_prop
  · change Measurable (fun q : ℝ × (ℝ × ℝ) =>
      cubicOriginLength (fun j => if j = 0 then Real.exp (q.1 / 2)
      else if j = 1 then Real.exp (q.1 / 2) * Real.sin q.2.1 / Real.sin (q.2.1 + q.2.2)
      else Real.exp (q.1 / 2) * Real.sin q.2.2 / Real.sin (q.2.1 + q.2.2)))
    unfold cubicOriginLength
    norm_num
    fun_prop

open Classical in
private def codeOriginLengthAt (c : Code) : Option (List Bool) → ℝ
  | none => originLengthData (0,none)
  | some p => if ValidAddress c p then
      originLengthData (((trace c p).map Prod.snd).getD 0,
        (trace c p).bind (fun q => nodeAngles c q.1))
    else 0

private theorem measurable_codeOriginLengthAt (a : Option (List Bool)) :
    Measurable (fun c => codeOriginLengthAt c a) := by
  cases a with
  | none => exact measurable_const
  | some p =>
    exact Measurable.ite (measurableSet_validAddress p)
      (measurable_originLengthData.comp
        ((measurable_trace_label p).prodMk (measurable_trace_angles p))) measurable_const

private theorem codeOriginLengthAt_vertex (c : Code) (v : Vertex c) :
    codeOriginLengthAt c v.val = vertexOriginLength c v := by
  rcases v with ⟨p,h⟩
  cases p with
  | none => rfl
  | some p =>
    change ValidAddress c p at h
    simp only [codeOriginLengthAt,ite_eq_left h,vertexOriginLength,vertexAngles,Option.bind_some]
    cases ha : (trace c p).bind (fun q => nodeAngles c q.1) <;>
      simp only [originLengthData]
    · rfl
    · congr 1
      funext i
      simp only [vertexLambdas,vertexAngles,Option.bind_some,ha,incomingLambda,incomingLabel]

private theorem finiteOriginScale_eq_tsum (t : FiniteTree) [Fintype (Vertex (.inl t))] :
    finiteOriginScale t = ∑' a, codeOriginLengthAt (.inl t) a := by
  let V : Set (Option (List Bool)) := {a | match a with
    | none => True
    | some p => ValidAddress (.inl t) p}
  let : Fintype V := (inferInstance : Fintype (Vertex (.inl t)))
  have hSupport : Function.support (codeOriginLengthAt (.inl t)) ⊆ V := by
    intro a ha
    cases a with
    | none => exact trivial
    | some p =>
      change ValidAddress (.inl t) p
      by_contra hn
      exact ha (by simp only [codeOriginLengthAt,ite_eq_right hn])
  rw [← tsum_subtype_eq_of_support_subset hSupport,tsum_fintype,finiteOriginScale]
  exact Finset.sum_congr rfl (fun v _ => (codeOriginLengthAt_vertex (.inl t) v).symm)

/-- The original sum of the actual unit-normalized origin horocycle pieces
is a Borel function of the strict finite tree. Its finite enumeration is
the original address incidence, so the choice of a realization does not
affect the value of this function. -/
theorem measurable_finiteOriginScale (F : ClassicalFiniteGeometrySource) :
    Measurable (fun t : StrictFiniteTree 0 =>
      letI := (F.realize t).verticesFinite
      letI := Fintype.ofFinite (Vertex (.inl t.val))
      finiteOriginScale t.val) := by
  have hMeas (a : Option (List Bool)) :
      Measurable (fun t : StrictFiniteTree 0 => codeOriginLengthAt (.inl t.val) a) :=
    (measurable_codeOriginLengthAt a).comp (measurable_inl.comp measurable_subtype_coe)
  have hm : Measurable (fun t : StrictFiniteTree 0 => ∑' a, codeOriginLengthAt (.inl t.val) a) :=
    Measurable.tsum hMeas
  have hEq : (fun t : StrictFiniteTree 0 =>
      letI := (F.realize t).verticesFinite
      letI := Fintype.ofFinite (Vertex (.inl t.val))
      finiteOriginScale t.val) = (fun t => ∑' a, codeOriginLengthAt (.inl t.val) a) := by
    funext t
    let _ := (F.realize t).verticesFinite
    let _ := Fintype.ofFinite (Vertex (.inl t.val))
    exact finiteOriginScale_eq_tsum t.val
  rwa [hEq]

/-- The exact width of the chosen original origin lift in the constant old
root frame. The definition uses the original sum over the same triangles. -/
def finiteOriginPeriod (t : StrictFiniteTree 0) (R : FiniteRealization t.val) : ℝ :=
  letI := R.verticesFinite
  letI := Fintype.ofFinite (Vertex (.inl t.val))
  (Real.sqrt 2 / finiteOriginScale t.val)⁻¹

theorem measurable_finiteOriginPeriod (F : ClassicalFiniteGeometrySource) :
    Measurable (fun t => finiteOriginPeriod t (F.realize t)) :=
  (measurable_const.div (measurable_finiteOriginScale F)).inv

/-- A unit-width frame anchored at the old root cusp. Its horizontal phase
is the actual old root lift, and its width is the actual original period. -/
def finiteOriginUnitFrame (t : StrictFiniteTree 0) (R : FiniteRealization t.val) : SL(2, ℝ) :=
  oldOpeningOriginFrame⁻¹ * diagonal (Real.log (finiteOriginPeriod t R))

private theorem continuous_diagonal : Continuous WP.Geometry.HyperbolicModel.Axial.diagonal := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · change Continuous (fun t : ℝ => Real.exp (t / 2))
    fun_prop
  · change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  · change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  · change Continuous (fun t : ℝ => (Real.exp (t / 2))⁻¹)
    exact (Real.continuous_exp.comp (continuous_id.div_const 2)).inv₀ (fun _ => Real.exp_ne_zero _)

theorem measurable_finiteOriginUnitFrame (F : ClassicalFiniteGeometrySource) :
    Measurable (fun t => finiteOriginUnitFrame t (F.realize t)) :=
  measurable_const.mul (continuous_diagonal.measurable.comp (measurable_finiteOriginPeriod F).log)

/-- On the old strict finite surface, the unit-width frame normalizes a
genuine primitive generator of the original origin cusp. Its two SL signs
are kept, and the original coherent deck group is unchanged. -/
theorem finiteOriginUnitFrame_primitive (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    ∃ p : R.cusps.lift.group, p ∈ primitiveParabolics R.cusps.lift.group ∧
      (inFrame (finiteOriginUnitFrame t R) p = unipotent 1 ∨
        inFrame (finiteOriginUnitFrame t R) p = -unipotent 1) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let κ := R.cusps.atlas.generator (R.cusps.labels i)
  let w := finiteOriginPeriod t R
  have hw : 0 < w := by
    dsimp [w,finiteOriginPeriod]
    exact inv_pos.mpr (div_pos (by positivity)
      (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t))
  obtain ⟨γ,hγ⟩ := old_opening_origin_cusp_period_in_frame t R
  let c := MulAut.conj γ
  let p := c κ
  have hp := atlas_generator_primitive R.cusps.lift.group R.cusps.atlas (R.cusps.labels i)
  have hpTrace : Matrix.trace (p : SL(2, ℝ)).val = Matrix.trace (κ : SL(2, ℝ)).val := by
    simpa only [p,c,MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_inv,inFrame,inv_inv]
      using trace_inFrame ((γ : SL(2, ℝ))⁻¹) (κ : SL(2, ℝ))
  refine ⟨p, ⟨?_,?_ ,?_⟩, ?_⟩
  · intro h
    exact hp.1 (c.injective (h.trans (map_one c).symm))
  · change |Matrix.trace (p : SL(2, ℝ)).val| = 2
    rw [hpTrace]
    exact hp.2.1
  · intro a k hk h
    have he : (c.symm a)^k = κ := c.injective (by simpa only [map_pow,MulEquiv.apply_symm_apply] using h)
    exact hp.2.2 _ _ hk he
  let B := oldOpeningOriginFrame
  let D := diagonal (Real.log w)
  have hForm : inFrame B⁻¹ (p : SL(2, ℝ)) = unipotent w ∨
      inFrame B⁻¹ (p : SL(2, ℝ)) = -unipotent w := by
    simpa only [p,c,MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_inv,inFrame,inv_inv,
      B,κ,i,w,finiteOriginPeriod] using hγ
  have he : inFrame (B⁻¹ * D) (p : SL(2, ℝ)) = D⁻¹ * inFrame B⁻¹ (p : SL(2, ℝ)) * D := by
    unfold inFrame
    group
  have hh : (Real.exp (Real.log w / 2))⁻¹ ^ 2 * w = 1 := by
    rw [inv_pow,pow_two,← Real.exp_add,add_halves,Real.exp_log hw,inv_mul_cancel₀ hw.ne']
  have hn : D⁻¹ * unipotent w * D = unipotent 1 :=
    (diagonal_inverse_conjugate_unipotent (Real.log w) w).trans (congrArg unipotent hh)
  change inFrame (B⁻¹ * D) (p : SL(2, ℝ)) = _ ∨ inFrame (B⁻¹ * D) (p : SL(2, ℝ)) = _
  rw [he]
  rcases hForm with h | h
  · exact Or.inl (h ▸ hn)
  · exact Or.inr (by rw [h,mul_neg,neg_mul,hn])

end WP.V5.Brownian.BC
