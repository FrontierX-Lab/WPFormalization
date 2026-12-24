import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The cyclic lambda expression contracts with one physical cuff
twist by telescoping over the consecutive sides crossed by its lift. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace WP.V5.Brownian.BC

/-- Change of a physical log lambda in real endpoint and positive row
log-scale coordinates, where the two endpoints are finite and distinct. -/
def actualOriginFiniteLogLambdaVariation (x y dx dy ux uy : ℝ) : ℝ :=
  ux + uy + (dy - dx)/(y - x)

/-- The derivative of the log lambda when the negative endpoint is moved
by the actual diagonal hyperbolic translation while its mate stays put. -/
def actualOriginCrossingTwistRate (x y : ℝ) : ℝ :=
  (x + y)/(2*(x - y))

/-- The primitive on a crossing side of the cyclic expression
contracted against one physical twist. -/
def actualOriginTwistStripPrimitive (x y dx dy ux uy : ℝ) : ℝ :=
  actualOriginCrossingTwistRate x y * (ux - uy) + (dy - dx)/(2*(y - x))

/-- In a triangle with one negative and two positive endpoints, the
actual twist contraction is twice the incoming minus the outgoing primitive. -/
theorem actual_origin_twist_strip_one_negative
    (x b c dx db dc ux ub uc : ℝ) (hxb : x < b) (hbc : b < c) :
    let u : Fin 3 → ℝ := ![actualOriginCrossingTwistRate x b,0,actualOriginCrossingTwistRate x c]
    let v : Fin 3 → ℝ := ![actualOriginFiniteLogLambdaVariation x b dx db ux ub,
      actualOriginFiniteLogLambdaVariation b c db dc ub uc,
      actualOriginFiniteLogLambdaVariation x c dx dc ux uc]
    actualOriginCyclicLogLambdaPair u v =
      2 * (actualOriginTwistStripPrimitive x b dx db ux ub -
        actualOriginTwistStripPrimitive x c dx dc ux uc) := by
  dsimp [actualOriginCyclicLogLambdaPair,actualOriginFiniteLogLambdaVariation,
    actualOriginCrossingTwistRate,actualOriginTwistStripPrimitive]
  have hxc := hxb.trans hbc
  field_simp [sub_ne_zero.mpr hxb.ne,sub_ne_zero.mpr hxb.ne',
    sub_ne_zero.mpr hxc.ne,sub_ne_zero.mpr hxc.ne',sub_ne_zero.mpr hbc.ne']
  ring

/-- In a triangle with two negative and one positive endpoints, the
same primitive is read in the actual opposite crossing order. -/
theorem actual_origin_twist_strip_two_negative
    (x b c dx db dc ux ub uc : ℝ) (hxb : x < b) (hbc : b < c) :
    let u : Fin 3 → ℝ := ![actualOriginCrossingTwistRate x c,0,actualOriginCrossingTwistRate b c]
    let v : Fin 3 → ℝ := ![actualOriginFiniteLogLambdaVariation x c dx dc ux uc,
      actualOriginFiniteLogLambdaVariation x b dx db ux ub,
      actualOriginFiniteLogLambdaVariation b c db dc ub uc]
    actualOriginCyclicLogLambdaPair u v =
      2 * (actualOriginTwistStripPrimitive b c db dc ub uc -
        actualOriginTwistStripPrimitive x c dx dc ux uc) := by
  dsimp [actualOriginCyclicLogLambdaPair,actualOriginFiniteLogLambdaVariation,
    actualOriginCrossingTwistRate,actualOriginTwistStripPrimitive]
  have hxc := hxb.trans hbc
  field_simp [sub_ne_zero.mpr hxb.ne',sub_ne_zero.mpr hbc.ne,
    sub_ne_zero.mpr hbc.ne',sub_ne_zero.mpr hxc.ne,sub_ne_zero.mpr hxc.ne']
  ring

/-- The physical deck period on a cuff scales the endpoint positions
and shifts both row log-scales equally. The strip endpoint primitive
increases by half the variation of the same cuff length. -/
theorem actual_origin_twist_strip_primitive_under_period
    (x y dx dy ux uy R dl : ℝ) (hxy : x < y) (hR : 0 < R) :
    actualOriginTwistStripPrimitive (R*x) (R*y) (R*dx+R*dl*x) (R*dy+R*dl*y)
        (ux-dl/2) (uy-dl/2) =
      actualOriginTwistStripPrimitive x y dx dy ux uy + dl/2 := by
  unfold actualOriginTwistStripPrimitive actualOriginCrossingTwistRate
  have h' := mul_lt_mul_of_pos_left hxy hR
  field_simp [sub_ne_zero.mpr hxy.ne,sub_ne_zero.mpr hxy.ne',
    sub_ne_zero.mpr h'.ne,sub_ne_zero.mpr h'.ne']
  ring

/-- The complete period has exactly the FN length contraction whenever
the geometric crossing strip uses the original cyclic triangles. -/
theorem actual_origin_twist_strip_contraction
    (N : ℕ) (P C : ℕ → ℝ) (dl : ℝ)
    (hPair : ∀ k < N, C k = 2 * (P k - P (k + 1)))
    (hPeriod : P N = P 0 + dl / 2) :
    ∑ k ∈ Finset.range N, C k = -dl := by
  calc
    _ = ∑ k ∈ Finset.range N, 2*(P k - P (k+1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hPair k (Finset.mem_range.mp hk)
    _ = 2*(P 0 - P N) := by
      rw [←Finset.mul_sum]
      congr 1
      simpa only [neg_sub_neg] using (Finset.sum_range_sub (fun k => -P k) N)
    _ = -dl := by rw [hPeriod]; ring

end WP.V5.Brownian.BC
