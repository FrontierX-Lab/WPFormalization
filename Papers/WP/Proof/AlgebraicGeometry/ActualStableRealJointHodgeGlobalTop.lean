import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFixedSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRealDiagram

/-! Smooth descent and closedness on the original real stable atlas. -/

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

local notation "C" => Pieces.diagram (Joint.comparisons st)

theorem route_regular (a : Fin 10 → U.Sheets i z) :
    ∀ f ∈ U.route i z a, ∀ j k, AnalyticAt ℂ (fun v => (f v).val j k) z.val := by
  intro f hf
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Gauge.regular _

theorem frozen_smooth (c : ℂ) (a : Fin 10 → U.Sheets i z) :
    ContDiffAt ℝ ∞ (U.frozen i z c a) z.val := by
  exact (U.weight_smooth i z (a 0)).smul
    (fixed_smooth c (fun v j => fderiv ℝ (U.weight i z (a j.succ)) v)
      (fun j => (U.weight_smooth i z _).fderiv_right (by simp))
      (U.route i z a) (U.route_length i z a) (U.route_regular i z a))

theorem extended_smooth (c : ℂ) :
    ContDiffOn ℝ ∞ (U.extended i c) (P i).coordinates.domain := by
  intro v hv
  let x : (P i).coordinates.domain := ⟨v,hv⟩
  let _ := U.sheetsFintype i x
  apply ContDiffAt.contDiffWithinAt
  exact (ContDiffAt.sum (fun a _ => U.frozen_smooth i x c a)).congr_of_eventuallyEq
    (U.extended_near i x c)

def traceForm (c : ℂ) : (C).forms 18 :=
  ⟨fun j => U.extended j c,fun j => U.extended_smooth j c,
    fun j => U.extended_out j c,U.extended_pull c⟩

def traceClosed (c : ℂ) : (Joint.charts st).C.closedForms 18 :=
  realClosed (U.traceForm c)

theorem traceClosed_apply (c : ℂ) (x : RealModel d) (v : Fin 18 → RealModel d) :
    (U.traceClosed c).val.val i x v = U.extended i c (complexify d x) (complexify d ∘ v) :=
  realClosed_apply (U.traceForm c) i x v

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
