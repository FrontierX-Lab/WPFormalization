import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Rigidity

/-! Fixed oriented ideal-triangle side frames and the literal half-turn which
reverses the arclength coordinate s to c-s. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Local WP.V5.Brownian.BC.Geometry

def sideFrameSL (j : Fin 3) : SL(2,ℝ) :=
  if j = 0 then ⟨!![0,1;-1,1],by norm_num [Matrix.det_fin_two]⟩
  else if j = 1 then ⟨!![1,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
  else 1

def sideFrame (j : Fin 3) : PSL2 := QuotientGroup.mk (sideFrameSL j)

def reversalSL (c : ℝ) : SL(2,ℝ) :=
  ⟨!![0,-Real.exp (-c/2);Real.exp (c/2),0],by
    simp only [Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_zero,zero_sub,neg_mul,neg_neg]
    rw [←Real.exp_add]
    ring_nf
    exact Real.exp_zero⟩

def reversal (c : ℝ) : PSL2 := QuotientGroup.mk (reversalSL c)

@[fun_prop] theorem continuous_reversalSL : Continuous reversalSL := by
  apply continuous_induced_rng.mpr
  change Continuous (fun c : ℝ => !![0,-Real.exp (-c/2);Real.exp (c/2),0])
  fun_prop

@[fun_prop] theorem continuous_reversal : Continuous reversal :=
  QuotientGroup.continuous_mk.comp continuous_reversalSL

end WP.V5.Brownian.BC.SideDevelopment
