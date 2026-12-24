import Papers.WP.Proof.Local.BorderedWP.Coordinates
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Papers.WP.Proof.Local.WeilPetersson.CommutingSquareZeroForms
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.Data.List.OfFn

/-! The physical length and twist coordinates carry the Darboux form
and its exactly normalized Liouville measure on each fixed actual FN
chart. Identification with the geometric WP form is a separate statement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.Representation

variable (g n : ℕ)

local notation "r" => pantsDimension g n
local notation "V" => FNCoordinateSpace g n
local notation "VD" => Module.Dual ℝ (FNCoordinateSpace g n)
local notation "A" => ExteriorAlgebra ℝ (Module.Dual ℝ (FNCoordinateSpace g n))

private def fnLengthCovector (i : Fin r) : VD :=
  (LinearMap.proj i).comp (LinearMap.fst _ _ _)

private def fnTwistCovector (i : Fin r) : VD :=
  (LinearMap.proj i).comp (LinearMap.snd _ _ _)

/-- The physical Darboux form `∑ dℓᵢ ∧ dτᵢ` in the original chart. -/
def fnCoordinateDarbouxForm : LinearMap.BilinForm ℝ V :=
  ∑ i, (LinearMap.BilinForm.linMulLin (fnLengthCovector g n i) (fnTwistCovector g n i) -
    LinearMap.BilinForm.linMulLin (fnTwistCovector g n i) (fnLengthCovector g n i))

theorem fnCoordinateDarbouxForm_apply (v w : V) :
    fnCoordinateDarbouxForm g n v w =
      ∑ i, (v.1 i * w.2 i - v.2 i * w.1 i) := by
  simp [fnCoordinateDarbouxForm, fnLengthCovector, fnTwistCovector,
    LinearMap.sum_apply, LinearMap.BilinForm.linMulLin_apply]

/-- The same finite physical form is alternating and nondegenerate. -/
theorem fnCoordinateDarbouxForm_alternating_nondegenerate :
    (∀ v : V, fnCoordinateDarbouxForm g n v v = 0) ∧
      ∀ v : V, (∀ w, fnCoordinateDarbouxForm g n v w = 0) → v = 0 := by
  constructor
  · intro v
    simp [fnCoordinateDarbouxForm_apply, mul_comm]
  · intro v h
    apply Prod.ext
    · funext i
      have hi := h (0,Pi.single i 1)
      simpa [fnCoordinateDarbouxForm_apply,Pi.single_apply,mul_ite,eq_comm] using hi
    · funext i
      have hi := h (Pi.single i 1,0)
      simpa [fnCoordinateDarbouxForm_apply,Pi.single_apply,mul_ite,eq_comm] using hi

private def fnDarbouxFactor (i : Fin r) : A :=
  ExteriorAlgebra.ι ℝ (fnLengthCovector g n i) * ExteriorAlgebra.ι ℝ (fnTwistCovector g n i)

/-- The exterior algebra expression for the same physical Darboux form. -/
def fnCoordinateDarbouxExterior : A := ∑ i, fnDarbouxFactor g n i

private theorem exterior_pair_eq_ιMulti (a b : VD) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b =
      ExteriorAlgebra.ιMulti ℝ 2 ![a,b] := by
  simp [ExteriorAlgebra.ιMulti_apply]

/-- The Darboux form as an element of the second exterior power of the
dual to the physical length and twist coordinate space. -/
def fnCoordinateDarbouxTwoForm : ⋀[ℝ]^2 VD :=
  ∑ i, exteriorPower.ιMulti ℝ 2 ![fnLengthCovector g n i,fnTwistCovector g n i]

theorem fnCoordinateDarbouxTwoForm_coe :
    ((fnCoordinateDarbouxTwoForm g n : ⋀[ℝ]^2 VD) : A) = fnCoordinateDarbouxExterior g n := by
  rw [fnCoordinateDarbouxTwoForm,fnCoordinateDarbouxExterior]
  change (Submodule.subtype _) (∑ i, exteriorPower.ιMulti ℝ 2
    ![fnLengthCovector g n i,fnTwistCovector g n i]) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (exterior_pair_eq_ιMulti g n _ _).symm

/-- Pairing the exterior form against two actual tangent vectors recovers
the same alternating physical length and twist form. -/
theorem fnCoordinateDarbouxTwoForm_pairing (v w : V) :
    exteriorPower.pairingDual ℝ V 2 (fnCoordinateDarbouxTwoForm g n)
      (exteriorPower.ιMulti ℝ 2 ![v,w]) = fnCoordinateDarbouxForm g n v w := by
  rw [fnCoordinateDarbouxTwoForm, fnCoordinateDarbouxForm_apply, map_sum]
  simp_rw [LinearMap.sum_apply, exteriorPower.pairingDual_ιMulti_ιMulti]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.det_fin_two,fnLengthCovector,fnTwistCovector]

private theorem fnDarbouxFactor_commute (i j : Fin r) :
    Commute (fnDarbouxFactor g n i) (fnDarbouxFactor g n j) := by
  unfold fnDarbouxFactor
  rw [exterior_pair_eq_ιMulti, exterior_pair_eq_ιMulti]
  unfold Commute SemiconjBy
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
  norm_num

private theorem fnDarbouxFactor_square_zero (i : Fin r) :
    fnDarbouxFactor g n i * fnDarbouxFactor g n i = 0 := by
  let a := fnLengthCovector g n i
  let b := fnTwistCovector g n i
  let x : A := ExteriorAlgebra.ι ℝ a
  let y : A := ExteriorAlgebra.ι ℝ b
  have hYX : y*x = -(x*y) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap b a)
  have hXX : x*x = 0 := ExteriorAlgebra.ι_sq_zero a
  change (x*y)*(x*y) = 0
  calc
    (x*y)*(x*y) = x*(y*x)*y := by noncomm_ring
    _ = 0 := by rw [hYX,mul_neg,← mul_assoc,hXX,zero_mul,neg_zero,zero_mul]

private def fnPairedCovector (p : Fin r × Fin 2) : VD :=
  if p.2 = 0 then fnLengthCovector g n p.1 else fnTwistCovector g n p.1

private def fnPairedVector (p : Fin r × Fin 2) : V :=
  if p.2 = 0 then (Pi.single p.1 1,0) else (0,Pi.single p.1 1)

/-- Length and corresponding physical twist occur successively in this
ordered coordinate coframe. -/
def fnDarbouxCoframe (i : Fin (r * 2)) : VD :=
  fnPairedCovector g n (finProdFinEquiv.symm i)

/-- The unit coordinate vectors in the same physical Darboux order. -/
def fnDarbouxFrame (i : Fin (r * 2)) : V :=
  fnPairedVector g n (finProdFinEquiv.symm i)

private theorem fnDarbouxCoframe_frame (i j : Fin (r * 2)) :
    fnDarbouxCoframe g n j (fnDarbouxFrame g n i) = if i = j then 1 else 0 := by
  obtain ⟨⟨a,s⟩,rfl⟩ := (finProdFinEquiv (m:=r) (n:=2)).surjective i
  obtain ⟨⟨b,t⟩,rfl⟩ := (finProdFinEquiv (m:=r) (n:=2)).surjective j
  fin_cases s <;> fin_cases t <;>
    simp [fnDarbouxCoframe,fnDarbouxFrame,fnPairedCovector,fnPairedVector,
      fnLengthCovector,fnTwistCovector,Pi.single_apply,Prod.ext_iff,eq_comm]

private theorem fnDarbouxFactor_list_product :
    (List.ofFn (fun i => fnDarbouxFactor g n i)).prod =
      ExteriorAlgebra.ιMulti ℝ (r*2) (fnDarbouxCoframe g n) := by
  rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_mul,List.prod_flatten]
  congr 1
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have hPair (j : Fin 2) : fnDarbouxCoframe g n ⟨i.val * 2 + j.val, by omega⟩ =
      fnPairedCovector g n (i,j) := by
    have he : (⟨i.val * 2 + j.val,by omega⟩ : Fin (r*2)) =
        (finProdFinEquiv (m:=r) (n:=2)) (i,j) := by
      apply Fin.ext
      change i.val * 2 + j.val = j.val + 2 * i.val
      omega
    rw [he]
    simp [fnDarbouxCoframe]
  have hPair0 : fnDarbouxCoframe g n ⟨i.val * 2,by omega⟩ = fnLengthCovector g n i := by
    simpa [fnPairedCovector] using hPair 0
  have hPair1 : fnDarbouxCoframe g n ⟨i.val * 2 + 1,by omega⟩ = fnTwistCovector g n i := by
    simpa [fnPairedCovector] using hPair 1
  simp [fnDarbouxFactor,hPair0,hPair1]

/-- The exact Liouville factorial leaves the physical coordinate volume
form, including when there are no interior cuffs. -/
theorem fnCoordinateDarbouxExterior_top_power :
    fnCoordinateDarbouxExterior g n ^ r =
      ((Nat.factorial r : ℕ) : A) *
        ExteriorAlgebra.ιMulti ℝ (r*2) (fnDarbouxCoframe g n) := by
  unfold fnCoordinateDarbouxExterior
  have hPow := sum_pow_card_of_commute_sq_zero (fnDarbouxFactor g n)
    (fnDarbouxFactor_commute g n) (fnDarbouxFactor_square_zero g n)
  rw [Fintype.card_fin] at hPow
  rw [hPow]
  congr 1
  have hL : (List.ofFn (id : Fin r → Fin r)).toFinset = Finset.univ := by
    ext i
    simp
  rw [← hL,Finset.noncommProd_toFinset _ _ _ (List.nodup_ofFn.mpr Function.injective_id)]
  simpa only [List.map_ofFn, Function.comp_id] using fnDarbouxFactor_list_product g n

/-- Dividing the actual top exterior power by the exact factorial
gives the coordinate volume form for the Liouville density. -/
theorem fnCoordinateDarbouxExterior_normalized_top_power :
    ((Nat.factorial r : ℝ)⁻¹) • (fnCoordinateDarbouxExterior g n ^ r) =
      ((exteriorPower.ιMulti ℝ (r*2) (fnDarbouxCoframe g n) : ⋀[ℝ]^(r*2) VD) : A) := by
  rw [fnCoordinateDarbouxExterior_top_power, exteriorPower.ιMulti_apply_coe,
    Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℝ A), ← map_mul]
  have h : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  rw [inv_mul_cancel₀ h, map_one,one_mul]

/-- The normalized top exterior form evaluates to one on the exact
ordered physical coordinate unit vectors. -/
theorem fnDarboux_top_form_on_coordinate_frame :
    exteriorPower.pairingDual ℝ V (r*2)
      (exteriorPower.ιMulti ℝ (r*2) (fnDarbouxCoframe g n))
      (exteriorPower.ιMulti ℝ (r*2) (fnDarbouxFrame g n)) = 1 := by
  rw [exteriorPower.pairingDual_ιMulti_ιMulti]
  have hM : Matrix.of (fun i j => fnDarbouxCoframe g n j (fnDarbouxFrame g n i)) = 1 := by
    ext i j
    simp [fnDarbouxCoframe_frame,Matrix.one_apply]
  rw [hM,Matrix.det_one]

/-- The actual volume density of the normalized local Liouville form,
relative to Lebesgue measure in the original physical coordinates. -/
def fnLocalLiouvilleMeasure : Measure (PositiveFNDomain g n) :=
  ENNReal.ofReal |exteriorPower.pairingDual ℝ V (r*2)
    (exteriorPower.ιMulti ℝ (r*2) (fnDarbouxCoframe g n))
    (exteriorPower.ιMulti ℝ (r*2) (fnDarbouxFrame g n))| • positiveCoordinateMeasure g n

theorem fnLocalLiouvilleMeasure_eq_positiveCoordinateMeasure :
    fnLocalLiouvilleMeasure g n = positiveCoordinateMeasure g n := by
  rw [fnLocalLiouvilleMeasure, fnDarboux_top_form_on_coordinate_frame]
  simp

/-- Pulling back the normalized physical Liouville measure through the
actual marked chart gives exactly the previously constructed marked measure. -/
theorem markedFNMeasure_eq_localLiouvilleMeasure
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) :
    markedFNMeasure F = (fnLocalLiouvilleMeasure g n).map F.chart.symm := by
  rw [fnLocalLiouvilleMeasure_eq_positiveCoordinateMeasure]
  rfl

/-- The same local Liouville identity holds on every original fixed
boundary face, with the exact same physical length and twist coordinates. -/
theorem borderedMarkedFNMeasure_eq_localLiouvilleMeasure
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L) :
    BorderedWP.markedFNMeasure F = (fnLocalLiouvilleMeasure g n).map F.chart.symm := by
  rw [fnLocalLiouvilleMeasure_eq_positiveCoordinateMeasure]
  rfl

end WP.V5.Local.WPSource
