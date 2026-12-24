import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeConnection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFiltration
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNewtonForms

/-! The partition connection's full curvature and the degree-nine truncation. -/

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

def squareMean : Mat (Model d) :=
  let _ := U.sheetsFintype i z
  ∑ a : U.Sheets i z, (U.weight i z a z.val : ℂ) • U.maurer i z a ^ 2

def holPart : Mat (Model d) := U.connection i z ^ 2 - U.squareMean i z

def curvature : RealMat (Model d) := -U.mixed i z + (U.holPart i z).map holMap

private theorem sq_degree (A : Mat (Model d))
    (h : ∀ r s, A r s ∈ ⋀[ℂ]^1 (Model d →L[ℂ] ℂ)) (r s : Fin 4) :
    (A ^ 2) r s ∈ ⋀[ℂ]^2 (Model d →L[ℂ] ℂ) := by
  rw [pow_two,Matrix.mul_apply,exteriorPower,show 2 = 1 + 1 from rfl,pow_add]
  exact Submodule.sum_mem _ fun k _ => Submodule.mul_mem_mul (h r k) (h k s)

theorem holPart_degree (r s : Fin 4) :
    U.holPart i z r s ∈ ⋀[ℂ]^2 (Model d →L[ℂ] ℂ) := by
  let _ := U.sheetsFintype i z
  rw [holPart,Matrix.sub_apply]
  refine Submodule.sub_mem _ (sq_degree _ (U.connection_degree i z) r s) ?_
  simp only [squareMean,Matrix.sum_apply,Matrix.smul_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (sq_degree _ (U.maurer_degree i z a) r s)

theorem curvature_degree (r s : Fin 4) :
    U.curvature i z r s ∈ ⋀[ℂ]^2 (Model d →L[ℝ] ℂ) := by
  rw [curvature,Matrix.add_apply,Matrix.neg_apply,Matrix.map_apply]
  refine Submodule.add_mem _ (Submodule.neg_mem _ (U.mixed_degree i z r s)) ?_
  have hm := (exteriorPower.map 2 (holCovector (V := Model d))
    ⟨_,U.holPart_degree i z r s⟩).property
  rw [exteriorPower.coe_map] at hm
  exact hm

theorem curvature_ninth : U.curvature i z ^ 9 = -(U.mixed i z ^ 9) := by
  let _ := U.sheetsFintype i z
  have hd : Module.finrank ℂ (Model d) ≤ 9 := by
    simp [Model,WP.dimension]
  exact ninth_neg_add_hol hd (U.mixed i z)
    (filtration_slots Finset.univ (U.dw i z) (U.maurer i z)
      (fun a _ => U.maurer_degree i z a)) _ (U.holPart_degree i z)

theorem sumTop_full (c : ℂ) (v : Fin 18 → Model d) :
    U.sumTop i z c v = (-c * readExterior v (U.curvature i z ^ 9).trace).re := by
  rw [U.curvature_ninth,trace_neg,map_neg,neg_mul_neg,sumTop_power]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
