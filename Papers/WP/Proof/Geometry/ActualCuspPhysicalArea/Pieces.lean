import Papers.WP.Proof.Geometry.ActualCuspPhysicalArea.Coordinates

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspPhysicalArea
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal MatrixGroups Pointwise

/-- The actual chart's canonical ofComplex totalization is Borel. Every
geometric theorem below still restricts to the genuine positive-height domain. -/
lemma physicalPoint_measurable (Y:ℝ):Measurable (physicalPoint Y):=by
  apply (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurable_comp_iff).mp
  have hh:(fun p:ℝ×ℝ=>(physicalPoint Y p:ℂ))=(fun p:ℝ×ℝ=>
      if 0<Y+p.2 then (p.1:ℂ)+((Y+p.2:ℝ):ℂ)*Complex.I
      else ((Classical.choice (inferInstance:Nonempty ℍ):ℍ):ℂ)):=by
    funext p
    simp only [physicalPoint,UpperHalfPlane.ofComplex_apply_eq_ite]
    by_cases hp:0<Y+p.2
    · simp [hp]
    · simp [hp]
  change Measurable (fun p:ℝ×ℝ=>(physicalPoint Y p:ℂ))
  rw [hh]
  exact Measurable.ite (isOpen_lt continuous_const (continuous_const.add continuous_snd)).measurableSet
    (by fun_prop) measurable_const

lemma physicalPoint_injOn (Y:ℝ) {s:Set (ℝ×ℝ)} (hpos:∀p∈s,0<Y+p.2):
    InjOn (physicalPoint Y) s:=by
  intro p hp q hq h
  have hc:=congrArg (fun z:ℍ=>(z:ℂ)) h
  rw [physicalPoint_coe Y p (hpos p hp),physicalPoint_coe Y q (hpos q hq)] at hc
  exact planeShift_injective Y (Complex.measurableEquivRealProd.symm.injective hc)

lemma physicalPoint_image_measurable (Y:ℝ) {s:Set (ℝ×ℝ)} (hs:MeasurableSet s)
    (hpos:∀p∈s,0<Y+p.2):MeasurableSet (physicalPoint Y '' s):=
  hs.image_of_measurable_injOn (physicalPoint_measurable Y) (physicalPoint_injOn Y hpos)

/-- Any real SL frame of the SAME physical chart preserves the exact area;
no orientation/spin sign, half-area or theta-period convention is changed. -/
theorem volume_image_framedPoint (P:SL(2,ℝ)) (Y:ℝ) {s:Set (ℝ×ℝ)}
    (hs:MeasurableSet s) (hpos:∀p∈s,0<Y+p.2):
    volume ((fun p=>P • physicalPoint Y p) '' s)=
      ∫⁻p in s,ENNReal.ofReal (1/(Y+p.2)^2):=by
  have he:(fun p=>P • physicalPoint Y p) '' s=P • (physicalPoint Y '' s):=by
    change (fun p=>P • physicalPoint Y p) '' s=
      (fun z:ℍ=>P • z) '' (physicalPoint Y '' s)
    rw [image_image]
  rw [he]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) • (physicalPoint Y '' s))=_
  rw [measure_smul]
  exact volume_image_physicalPoint Y hs hpos

end WP.V5.Spectral.CuspPhysicalArea
