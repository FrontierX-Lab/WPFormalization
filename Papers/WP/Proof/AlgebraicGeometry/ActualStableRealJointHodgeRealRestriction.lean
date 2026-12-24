import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCenterChange

/-! Pullback of complex-valued real exterior forms and conjugation of the mixed slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix ExteriorAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

def realPre (f : V →L[ℂ] V) : (V →L[ℝ] ℂ) →ₗ[ℂ] (V →L[ℝ] ℂ) where
  toFun k := k.comp (f.restrictScalars ℝ)
  map_add' a b := by ext; rfl
  map_smul' c a := by ext; rfl

def realRestrict (f : V →L[ℂ] V) : ComplexForms V →ₐ[ℂ] ComplexForms V :=
  ExteriorAlgebra.map (realPre f)

theorem realRestrict_hol (f : V →L[ℂ] V) (a : Forms V) :
    realRestrict f (holMap a) = holMap (restrict f a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι b =>
    rw [holMap_ι,realRestrict,ExteriorAlgebra.map_apply_ι,restrict,
      ExteriorAlgebra.map_apply_ι,holMap_ι]
    rfl
  | mul a b ha hb => rw [map_mul,map_mul,ha,hb,map_mul,map_mul]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

theorem realRestrict_slots (f : V →L[ℂ] V) (w : V →L[ℝ] ℝ) (M : Mat V) :
    (realRestrict f).mapMatrix (slot w M) =
      slot (w.comp (f.restrictScalars ℝ)) ((restrict f).mapMatrix M) := by
  ext i j
  change realRestrict f (ι ℂ (Complex.ofRealCLM.comp w) * holMap (M i j)) = _
  rw [map_mul,realRestrict_hol,realRestrict,ExteriorAlgebra.map_apply_ι]
  rfl

def Gauge.forwardReal (g : Gauge z) : RealMat V := holMap.mapMatrix g.coeff

def Gauge.backReal (g : Gauge z) : RealMat V := holMap.mapMatrix g.back

theorem Gauge.real_cancel (g : Gauge z) : g.forwardReal * g.backReal = 1 := by
  rw [forwardReal,backReal,← map_mul,g.cancel,map_one]

theorem Gauge.real_cancel' (g : Gauge z) : g.backReal * g.forwardReal = 1 := by
  rw [forwardReal,backReal,← map_mul,g.cancel',map_one]

theorem slot_change (g : Gauge z) (w : V →L[ℝ] ℝ) (M : Mat V) :
    slot w (g.coeff * M * g.back) = g.forwardReal * slot w M * g.backReal := by
  ext i j
  simp only [slot,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  have h : holMap (g.coeff i r) = algebraMap ℂ (ComplexForms V) ((g.frame z).val i r) :=
    holMap.commutes _
  change _ = holMap (g.coeff i r) * _ * holMap (g.back k j)
  rw [h,← mul_assoc,← mul_assoc,(Algebra.commutes _ _).symm]
  simp only [mul_assoc]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
