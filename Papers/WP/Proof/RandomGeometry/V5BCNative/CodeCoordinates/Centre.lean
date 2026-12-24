import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Trace
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses

/-! The original lambda/midpoint coordinate, as a Borel function of the
literal trace. No positivity restriction is needed for these total formulas. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory WP.V5.Brownian.BC.Geometry Common SideDevelopment

@[fun_prop] theorem measurable_sideCentre (j : Fin 3) :
    Measurable (fun L : Fin 3 → ℝ => sideCentre L j) := by
  by_cases h0 : j = 0
  · simp only [sideCentre,ite_eq_left h0,horocycleData]
    fun_prop
  · by_cases h1 : j = 1
    · simp only [sideCentre,ite_eq_right h0,ite_eq_left h1,horocycleData]
      fun_prop
    · simp only [sideCentre,ite_eq_right h0,ite_eq_right h1,horocycleData]
      fun_prop

def centreFromData (j : Fin 3) (q : ℝ × Option (ℝ×ℝ)) : ℝ :=
  match q.2 with
  | none => 0
  | some ab => sideCentre (fun i => let L := Real.exp (q.1/2)
      if i = 0 then L else if i = 1 then L * Real.sin ab.1 / Real.sin (ab.1+ab.2)
      else L * Real.sin ab.2 / Real.sin (ab.1+ab.2)) j

@[fun_prop] theorem measurable_centreFromData (j : Fin 3) : Measurable (centreFromData j) := by
  apply measurable_prod_option
  · exact measurable_const
  · apply (measurable_sideCentre j).comp
    apply measurable_pi_iff.mpr
    intro i
    by_cases h0 : i = 0
    · simp only [ite_eq_left h0]
      fun_prop
    · by_cases h1 : i = 1
      · simp only [ite_eq_right h0,ite_eq_left h1]
        fun_prop
      · simp only [ite_eq_right h0,ite_eq_right h1]
        fun_prop

theorem addressCentre_trace_formula (c : Code) (p : List Bool) (j : Fin 3) :
    addressCentre c p j = if ValidAddress c p then
      centreFromData j (((trace c p).map Prod.snd).getD 0,
        (trace c p).bind (fun q => nodeAngles c q.1)) else 0 := by
  classical
  unfold addressCentre
  split_ifs with h
  · cases ha : (trace c p).bind (fun q => nodeAngles c q.1) <;>
      simp only [vertexCentre,vertexAngles,addressVertex,Option.bind_some,centreFromData,ha]
    congr 1
    funext i
    simp only [vertexLambdas,vertexAngles,Option.bind_some,ha,incomingLambda,incomingLabel]
  · rfl

@[fun_prop] theorem measurable_addressCentre (p : List Bool) (j : Fin 3) :
    Measurable (fun c : Code => addressCentre c p j) := by
  simp_rw [addressCentre_trace_formula]
  exact Measurable.ite (measurableSet_validAddress p)
    ((measurable_centreFromData j).comp
      ((measurable_trace_label p).prodMk (measurable_trace_angles p))) measurable_const

end WP.V5.Brownian.BC.CodeCoordinates
