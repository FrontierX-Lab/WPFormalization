import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLogWeight

/-! The weighted logarithm combines the determinant and all marked cotangent norms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr

private theorem cast_form {A B : OpenComplexLineFrames (charts hr).C} (e : A = B)
    (u : Interior hr A) (h : Interior hr B = Interior hr A) :
    (h.mpr u).realForm = u.realForm := by
  subst B
  rfl

theorem cotangent_real (k : Fin n) (u : Hermitian.Metric (SmoothCurves.line hr (cotangent hr k)))
    (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    (cotangentChern hr k u).realForm i x =
      dc (rotation d₀) (logWeight hr (cotangent hr k) u i) x := by
  let _ := finiteType hr
  rw [← real_chern hr _ u (change_holomorphic R k) i hx]
  unfold cotangentChern
  dsimp only [id]
  rw [cast_form hr (change_real R k)]

namespace Metrics

variable {hr} (N : Metrics hr) (L : Fin n → ℝ)

def weight (i : Idx) (x : V) :=
  2 * Real.pi ^ 2 * logWeight hr _ N.logarithmic i x +
    ∑ k, (L k ^ 2 / 2) * logWeight hr _ (N.marked k) i x

theorem smooth_weight (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    ContDiffAt ℝ ∞ (N.weight L i) x :=
  (contDiffAt_const.mul (logWeight_smooth hr _ N.logarithmic i hx)).add
    (ContDiffAt.sum (fun k _ => contDiffAt_const.mul (logWeight_smooth hr _ (N.marked k) i hx)))

theorem form_weight (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    (N.connections.potential L).form i x = dc (rotation d₀) (N.weight L i) x := by
  let a := logWeight hr _ N.logarithmic i
  let b (k : Fin n) := logWeight hr _ (N.marked k) i
  have ha : DifferentiableAt ℝ a x :=
    (logWeight_smooth hr _ N.logarithmic i hx).differentiableAt (by simp)
  have hb (k : Fin n) : DifferentiableAt ℝ (b k) x :=
    (logWeight_smooth hr _ (N.marked k) i hx).differentiableAt (by simp)
  have hc (k : Fin n) : DifferentiableAt ℝ (fun y => L k ^ 2 / 2 * b k y) x :=
    (hb k).const_mul _
  have he (k : Fin n) :
      (N.connections.marked k).realForm i x = dc (rotation d₀) (b k) x :=
    cotangent_real hr k _ i hx
  have he' : N.connections.logarithmic.realForm i x = dc (rotation d₀) a x :=
    real_chern hr _ _ (detFactor_analytic R (frames hr)) i hx
  have hd : fderiv ℝ (N.weight L i) x = (2 * Real.pi ^ 2) • fderiv ℝ a x +
      ∑ k, (L k ^ 2 / 2) • fderiv ℝ (b k) x := by
    rw [show N.weight L i = fun y => 2 * Real.pi ^ 2 * a y +
      ∑ k, L k ^ 2 / 2 * b k y from rfl]
    rw [fderiv_fun_add (ha.const_mul _) (DifferentiableAt.fun_sum fun k _ => hc k),
      fderiv_fun_sum (fun k _ => hc k), fderiv_const_mul ha]
    simp only [fderiv_const_mul (hb _)]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [Connections.potential,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,he,he',
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply,_root_.add_apply,_root_.smul_apply,_root_.sum_apply,
    dc_apply,hd,smul_eq_mul,mul_add,
    Finset.mul_sum]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem curvature_weight (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    N.curvature L i x = extDeriv (dc (rotation d₀) (N.weight L i)) x := by
  have h : (N.connections.potential L).form i =ᶠ[𝓝 x] dc (rotation d₀) (N.weight L i) :=
    ((smooth_open hr i).eventually_mem hx).mono fun _ hy => N.form_weight L i hy
  exact (N.connections.derivative L i hx).symm.trans h.extDeriv_eq

end Metrics
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
