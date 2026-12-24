import Papers.WP.Proof.Local.WeilPetersson.ActualFNLiouvilleForm
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The period-one angular normalization of the literal physical FN
twist gives the moment coordinate `ℓ²/2` with its exact Darboux sign. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace WP.V5.Local.WPSource

open WP.V5.Local.Statements

variable (g n : ℕ)

local notation "r" => pantsDimension g n
local notation "V" => FNCoordinateSpace g n

private def fnLengthDifferential (i : Fin r) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst _ _ _)

private def fnAngleDifferential (i : Fin r) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd _ _ _)

/-- A unit change in angular coordinate produces the full physical
length twist in the actual length and twist chart. -/
def fnAngularToPhysicalCoordinates (x : V) : V :=
  (x.1,fun i => x.1 i * x.2 i)

/-- The unit angle is exactly the existing physical full twist, with
the original period equal to the actual cuff length. -/
theorem fnAngularToPhysicalCoordinates_full_turn (x : V) (i : Fin r) :
    fnAngularToPhysicalCoordinates g n (x.1,Function.update x.2 i (x.2 i + 1)) =
      fullTwistCoordinates g n i (fnAngularToPhysicalCoordinates g n x) := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases hj : j = i
    · subst j
      simp [fnAngularToPhysicalCoordinates,fullTwistCoordinates,mul_add]
    · simp [fnAngularToPhysicalCoordinates,fullTwistCoordinates,Function.update_of_ne hj]

/-- The moment coordinate for the unit-angle normalization. -/
def fnAngularToMomentCoordinates (x : V) : V :=
  (fun i => (x.1 i)^2 / 2,x.2)

def fnAngularToPhysicalDifferential (x : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.fst _ _ _).prod (ContinuousLinearMap.pi fun i =>
      x.1 i • fnAngleDifferential g n i + x.2 i • fnLengthDifferential g n i)

def fnAngularToMomentDifferential (x : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.pi fun i => x.1 i • fnLengthDifferential g n i).prod
    (ContinuousLinearMap.snd _ _ _)

theorem hasFDerivAt_fnAngularToPhysicalCoordinates (x : V) :
    HasFDerivAt (fnAngularToPhysicalCoordinates g n) (fnAngularToPhysicalDifferential g n x) x := by
  have hf := (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)).hasFDerivAt (x := x)
  refine hf.prodMk (hasFDerivAt_pi.mpr ?_)
  intro i
  exact ((fnLengthDifferential g n i).hasFDerivAt (x := x)).mul
    ((fnAngleDifferential g n i).hasFDerivAt (x := x))

theorem hasFDerivAt_fnAngularToMomentCoordinates (x : V) :
    HasFDerivAt (fnAngularToMomentCoordinates g n) (fnAngularToMomentDifferential g n x) x := by
  have ht := (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ)).hasFDerivAt (x := x)
  refine (hasFDerivAt_pi.mpr ?_).prodMk ht
  intro i
  have h := (fnLengthDifferential g n i).hasFDerivAt (x := x)
  convert (h.mul h).const_mul (1/2 : ℝ) using 1
  · funext q
    change (q.1 i)^2 / 2 = (1/2:ℝ)*(q.1 i*q.1 i)
    ring
  · apply ContinuousLinearMap.ext
    intro q
    change x.1 i*q.1 i = (1/2:ℝ)*(x.1 i*q.1 i+x.1 i*q.1 i)
    ring

/-- The original physical Darboux form pulls back through the normalized
angular coordinates as `∑ d(ℓᵢ²/2) ∧ dθᵢ`. -/
theorem fnPhysicalAngularMoment_darboux (x v w : V) :
    fnCoordinateDarbouxForm g n
        (fnAngularToPhysicalDifferential g n x v) (fnAngularToPhysicalDifferential g n x w) =
      fnCoordinateDarbouxForm g n
        (fnAngularToMomentDifferential g n x v) (fnAngularToMomentDifferential g n x w) := by
  simp only [fnCoordinateDarbouxForm_apply,fnAngularToPhysicalDifferential,
    fnAngularToMomentDifferential,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',ContinuousLinearMap.pi_apply,
    add_apply,smul_apply,smul_eq_mul,
    fnLengthDifferential,fnAngleDifferential,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Contracting in the unit angular direction gives the differential
of the exact half-square physical moment at that cuff. -/
theorem fnPhysicalDarboux_unitAngle_moment (x v : V) (i : Fin r) :
    fnCoordinateDarbouxForm g n (fnAngularToPhysicalDifferential g n x v)
        (fnAngularToPhysicalDifferential g n x (0,Pi.single i 1)) =
      (fnAngularToMomentDifferential g n x v).1 i := by
  rw [fnPhysicalAngularMoment_darboux, fnCoordinateDarbouxForm_apply]
  simp [fnAngularToMomentDifferential,fnLengthDifferential,Pi.single_apply,mul_ite,eq_comm]

end WP.V5.Local.WPSource
