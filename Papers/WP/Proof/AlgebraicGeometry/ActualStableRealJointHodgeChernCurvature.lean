import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeChernReading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeGaugeReading

/-! The matrix used in the trace integral is dA + A ∧ A for the actual partition connection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

open Matrix ExteriorAlgebra

def localA (t u : Model d) : Coeff4 :=
  let _ := U.sheetsFintype i z
  Neg.neg (∑ a : U.Sheets i z, weightedGauge (U.arrow i z a).gauge (U.weight i z a) t u)

theorem localA_smooth (u : Model d) (r s : Fin 4) :
    ContDiffAt ℝ ∞ (fun t => U.localA i z t u r s) z.val := by
  let _ := U.sheetsFintype i z
  simp only [localA,Matrix.neg_apply,Matrix.sum_apply]
  apply ContDiffAt.neg
  refine ContDiffAt.sum fun a _ => ?_
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z.val (U.weight_smooth i z a)).mul
    (logarithmic_smooth (U.arrow i z a).gauge u r s)

theorem connection_value (u : Model d) :
    (U.connection i z).map (valueOne u) = U.localA i z z.val u := by
  let _ := U.sheetsFintype i z
  ext r s
  simp only [connection,localA,Matrix.map_apply,Matrix.neg_apply,Matrix.sum_apply,
    Matrix.smul_apply,map_neg,map_sum,map_smul,weightedGauge]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun M => (U.weight i z a z.val : ℂ) • M r s)
    (value_m (U.arrow i z a).gauge u)

theorem localA_direction (u v : Model d) (r s : Fin 4) :
    let _ := U.sheetsFintype i z
    fderiv ℝ (fun t => U.localA i z t v r s) z.val u =
      -(∑ a : U.Sheets i z, fderiv ℝ
        (fun t => weightedGauge (U.arrow i z a).gauge (U.weight i z a) t v r s) z.val u) := by
  let _ := U.sheetsFintype i z
  let B := fun a t => weightedGauge (U.arrow i z a).gauge (U.weight i z a) t v r s
  have hb (a) : DifferentiableAt ℝ (B a) z.val :=
    weightedGauge_differentiable _ _ ((U.weight_smooth i z a).differentiableAt (by simp)) v r s
  simp only [localA,Matrix.neg_apply,Matrix.sum_apply]
  rw [fderiv_fun_neg,fderiv_fun_sum (A := B) (fun a _ => hb a),
    _root_.neg_apply,_root_.sum_apply]

theorem localA_curl (u v : Model d) (r s : Fin 4) :
    fderiv ℝ (fun t => U.localA i z t v r s) z.val u -
      fderiv ℝ (fun t => U.localA i z t u r s) z.val v =
      -(readExterior ![u,v] (U.mixed i z r s) + valueTwo u v (U.squareMean i z r s)) := by
  let _ := U.sheetsFintype i z
  have h := U.localA_direction i z
  dsimp only at h
  rw [h,h,neg_sub_neg,← neg_sub]
  simp only [mixed,squareMean,Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => weightedGauge_curl _ _
    ((U.weight_smooth i z a).differentiableAt (by simp)) u v r s

theorem curvature_value (u v : Model d) (r s : Fin 4) :
    readExterior ![u,v] (U.curvature i z r s) =
      fderiv ℝ (fun t => U.localA i z t v r s) z.val u -
      fderiv ℝ (fun t => U.localA i z t u r s) z.val v +
      (U.localA i z z.val u * U.localA i z z.val v -
        U.localA i z z.val v * U.localA i z z.val u) r s := by
  rw [localA_curl,curvature,Matrix.add_apply,Matrix.neg_apply,Matrix.map_apply,map_add,map_neg]
  change -_ + valueTwo u v (U.holPart i z r s) = _
  rw [holPart,Matrix.sub_apply,map_sub,valueTwo_square _ (U.connection_degree i z),
    connection_value,connection_value]
  abel

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
