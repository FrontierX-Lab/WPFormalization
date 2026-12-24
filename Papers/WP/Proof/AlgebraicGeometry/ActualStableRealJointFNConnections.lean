import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPotential

/-! Chern connections for the logarithmic and cotangent lines on the smooth-curve locus. -/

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


open ContinuousAlternatingMap

/-- A connection may be singular at the boundary. No extension to nodal curves is required. -/
structure Interior (M : OpenComplexLineFrames (charts hr).C) where
  localForm : Idx → V → V [⋀^Fin 1]→L[ℝ] ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (localForm i) (smoothOpen hr i)
  changeLocal : ∀ a x, x ∈ (charts hr).C.overlap a →
    x ∈ smoothOpen hr ((charts hr).C.source a) →
    localForm ((charts hr).C.source a) x =
      (localForm ((charts hr).C.target a) ((charts hr).C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ ((charts hr).C.arrow a) x) + complexLineGaugeForm (M.changeFrame a) x

namespace Interior

variable {hr} {M : OpenComplexLineFrames (charts hr).C} (u : Interior hr M)

def realForm (i : Idx) (x : V) : Alt d₀ 1 :=
  realChernCoefficient.compContinuousAlternatingMap (u.localForm i x)

def curvature (i : Idx) (x : V) : Alt d₀ 2 :=
  realChernCoefficient.compContinuousAlternatingMap (extDeriv (u.localForm i) x)

theorem real_smooth (i : Idx) : ContDiffOn ℝ ∞ (u.realForm i) (smoothOpen hr i) :=
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  T.contDiff.comp_contDiffOn (u.smooth i)

theorem real_change (a) (x : V) (hx : x ∈ (charts hr).C.overlap a)
    (hs : x ∈ smoothOpen hr ((charts hr).C.source a)) :
    u.realForm ((charts hr).C.source a) x =
      (u.realForm ((charts hr).C.target a) ((charts hr).C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ ((charts hr).C.arrow a) x) + lineGaugeJump M a x := by
  rw [realForm,u.changeLocal a x hx hs]
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  exact map_add T _ _

theorem derivative (i : Idx) {x : V} (h : x ∈ smoothOpen hr i) :
    extDeriv (u.realForm i) x = u.curvature i x :=
  extDeriv_compContinuousAlternatingMap realChernCoefficient _
    (((u.smooth i).contDiffAt ((smooth_open hr i).mem_nhds h)).differentiableAt (by simp))

end Interior

structure Connections where
  logarithmic : Interior hr (logarithmicLine hr)
  marked : ∀ i, Interior hr ((charts hr).X.line i ((charts hr).frames i))

namespace Connections

variable {hr} (U : Connections hr) (L : Fin n → ℝ)

private theorem sm (s : Finset (Fin n)) (i : Idx) :
    ContDiffOn ℝ ∞ (∑ k ∈ s, (L k ^ 2 / 2) • (U.marked k).realForm i) (smoothOpen hr i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact contDiffOn_const
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (((U.marked k).real_smooth i).const_smul (L k ^ 2 / 2)).add ih

def potential : Potential hr L where
  form i := (2 * Real.pi ^ 2) • U.logarithmic.realForm i +
    ∑ k, (L k ^ 2 / 2) • (U.marked k).realForm i
  smooth i := ((U.logarithmic.real_smooth i).const_smul (2 * Real.pi ^ 2)).add (U.sm L _ i)
  changeLocal a x hx hs := by
    let T := compContinuousLinearMapCLM (fderiv ℝ ((charts hr).C.arrow a) x)
      (F := ℝ) (ι := Fin 1)
    simp only [jump,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
      Interior.real_change _ a x hx hs,smul_add,Finset.sum_add_distrib]
    rw [add_add_add_comm]
    congr 1
    change _ = T _
    rw [map_add,map_smul,_root_.map_sum]
    simp only [map_smul]
    rfl

def curvature (i : Idx) (x : V) : Alt d₀ 2 :=
  (2 * Real.pi ^ 2) • U.logarithmic.curvature i x +
    ∑ k, (L k ^ 2 / 2) • (U.marked k).curvature i x

theorem derivative (i : Idx) {x : V} (h : x ∈ smoothOpen hr i) :
    extDeriv ((U.potential L).form i) x = U.curvature L i x := by
  let f (k : Fin n) := (L k ^ 2 / 2) • (U.marked k).realForm i
  have ds : ∀ s : Finset (Fin n), DifferentiableAt ℝ (∑ k ∈ s, f k) x := by
    intro s
    exact ((U.sm L s i).contDiffAt
        ((smooth_open hr i).mem_nhds h)).differentiableAt (by simp)
  have de (s : Finset (Fin n)) : extDeriv (∑ k ∈ s, f k) x =
      ∑ k ∈ s, (L k ^ 2 / 2) • (U.marked k).curvature i x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      simp only [extDeriv, Pi.zero_def,fderiv_fun_const]
      exact map_zero (alternatizeUncurryFinCLM ℝ V ℝ)
    | @insert k s hk ih =>
      have dk := ds {k}
      rw [Finset.sum_singleton] at dk
      rw [Finset.sum_insert hk,Finset.sum_insert hk,extDeriv_add dk (ds s),ih]
      unfold f
      rw [extDeriv_smul,(U.marked k).derivative i h]
  have du := (((U.logarithmic.real_smooth i).const_smul (2 * Real.pi ^ 2)).contDiffAt
    ((smooth_open hr i).mem_nhds h)).differentiableAt (by simp)
  exact (extDeriv_add du (ds Finset.univ)).trans
    (congrArg₂ (· + ·) (by
      change extDeriv ((2 * Real.pi ^ 2) • U.logarithmic.realForm i) x = _
      rw [extDeriv_smul,U.logarithmic.derivative i h]) (de Finset.univ) :
      _ = (2 * Real.pi ^ 2) • U.logarithmic.curvature i x +
        ∑ k, (L k ^ 2 / 2) • (U.marked k).curvature i x)

end Connections
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
