import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistOriginMeasure

/-! A Borel chamber restriction that retains the physical lengths and
carries one full real twist is an invertible signed origin change on
each fibre over those actual lengths. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace WP.V5.BoundaryRelabelProposal

variable {X : Type*} [MeasurableSpace X]

/-- The parameter space keeps the external and unchanged lengths in
its base. The inverse twists around the origin read at each actual base. -/
def chamberTwistCalibration (f : X × ℝ → X × ℝ) (hf : Measurable f)
    (sign : ℝ) (hSign : sign = 1 ∨ sign = -1)
    (hTwist : ∀ x t, f (x,t) = (x,(f (x,0)).2 + sign*t)) :
    X × ℝ ≃ᵐ X × ℝ := by
  let o (x : X) := (f (x,0)).2
  have ho : Measurable o := (hf.comp (measurable_id.prodMk measurable_const)).snd
  have hSq : sign*sign = 1 := by rcases hSign with h | h <;> simp [h]
  let g (p : X × ℝ) := (p.1,sign*(p.2-o p.1))
  refine ⟨⟨f,g,?_,?_⟩,hf,?_⟩
  · rintro ⟨x,t⟩
    rw [hTwist]
    apply Prod.ext
    · rfl
    change sign*(o x + sign*t-o x) = t
    calc
      _ = (sign*sign)*t := by ring
      _ = _ := by rw [hSq,one_mul]
  · rintro ⟨x,t⟩
    change f (x,sign*(t-o x)) = (x,t)
    rw [hTwist]
    apply Prod.ext
    · rfl
    change o x + sign*(sign*(t-o x)) = t
    rw [← mul_assoc,hSq,one_mul,add_sub_cancel]
  · exact measurable_fst.prodMk (measurable_const.mul (measurable_snd.sub (ho.comp measurable_fst)))

/-- The full measured parameter space is unchanged by calibration of one
physical twist, with arbitrary measurable origin at the actual base. -/
theorem chamber_twist_calibration_preserves_measure
    (μ : Measure X) [SFinite μ] (f : X × ℝ → X × ℝ) (hf : Measurable f)
    (sign : ℝ) (hSign : sign = 1 ∨ sign = -1)
    (hTwist : ∀ x t, f (x,t) = (x,(f (x,0)).2 + sign*t)) :
    MeasurePreserving f (μ.prod volume) (μ.prod volume) := by
  let s (x : X × ℝ) := (x.1,sign*x.2)
  let o (p : X × ℝ) := (p.1,(f (p.1,0)).2 + p.2)
  have ho : Measurable o := measurable_fst.prodMk
    (((hf.comp (measurable_fst.prodMk measurable_const)).snd).add measurable_snd)
  have hO : MeasurePreserving o (μ.prod volume) (μ.prod volume) := by
    apply measurePreserving_of_common_twist_covariance μ μ (volume : Measure ℝ) o ho
    · intro x a b
      change (x,(f (x,0)).2 + (a+b)) = (x,((f (x,0)).2 + a)+b)
      rw [add_assoc]
    · exact MeasurePreserving.id μ
  have hSignMP : MeasurePreserving (fun t : ℝ => sign*t) := by
    rcases hSign with h | h
    · simp only [h,one_mul]
      exact MeasurePreserving.id (volume : Measure ℝ)
    · simpa only [h,neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
  have hS := (MeasurePreserving.id μ).prod hSignMP
  have hEq : f = o ∘ s := funext (fun ⟨x,t⟩ => hTwist x t)
  rw [hEq]
  exact hO.comp hS

/-- A Borel change of the internal chamber coordinates which preserves
the actual fibre measure at every fixed common length preserves the
product measure across all those parameters. -/
theorem chamber_coordinate_measurePreserving_over_lengths
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) [SFinite μ] [SFinite ν] [SFinite ξ]
    (F : X × Y → X × Z) (hF : Measurable F)
    (hBase : ∀ p, (F p).1 = p.1)
    (hFibre : ∀ x, MeasurePreserving (fun y => (F (x,y)).2) ν ξ) :
    MeasurePreserving F (μ.prod ν) (μ.prod ξ) := by
  refine ⟨hF,Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply hF hT,Measure.prod_apply (hF hT),Measure.prod_apply hT]
  apply lintegral_congr
  intro x
  let f (y : Y) := (F (x,y)).2
  have hSect : MeasurableSet (Prod.mk x ⁻¹' T) := measurable_prodMk_left hT
  have he : Prod.mk x ⁻¹' (F ⁻¹' T) = f ⁻¹' (Prod.mk x ⁻¹' T) := by
    ext y
    change F (x,y) ∈ T ↔ (x,f y) ∈ T
    have h : F (x,y) = (x,f y) := Prod.ext (hBase (x,y)) rfl
    rw [← h]
  rw [he]
  have h := congrArg (fun m : Measure Z => m (Prod.mk x ⁻¹' T)) (hFibre x).map_eq
  rwa [Measure.map_apply (hFibre x).measurable hSect] at h

#print axioms chamberTwistCalibration
#print axioms chamber_twist_calibration_preserves_measure
#print axioms chamber_coordinate_measurePreserving_over_lengths

end WP.V5.BoundaryRelabelProposal
