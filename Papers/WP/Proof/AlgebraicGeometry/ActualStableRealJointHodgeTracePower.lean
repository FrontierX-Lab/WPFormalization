import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCurvature

/-! Evaluation of the compact trace representative by a single ninth matrix power. -/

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

def evaluate (c : ℂ) (v : Fin 18 → Model d) : RealMat (Model d) →ₗ[ℝ] ℝ where
  toFun A := (c * readExterior v A.trace).re
  map_add' A B := by rw [trace_add,map_add,mul_add,Complex.add_re]
  map_smul' r A := by
    rw [trace_smul,LinearMap.map_smul_of_tower,mul_smul_comm]
    exact map_smul Complex.reCLM r _

theorem pieceTop_path (a : Fin 10 → U.Sheets i z) (c : ℂ) (v : Fin 18 → Model d) :
    U.pieceTop i z c a v =
      evaluate c v (U.weight i z (a 0) z.val • Chain.path (U.edge i z) a) := by
  let M := fun k : Fin 9 => U.maurer i z (a k.succ) - U.maurer i z (a k.castSucc)
  have h : ∀ k r s, M k r s ∈ ⋀[ℂ]^1 (Model d →L[ℂ] ℂ) :=
    fun k r s => Submodule.sub_mem _ (U.maurer_degree i z (a k.succ) r s)
      (U.maurer_degree i z (a k.castSucc) r s)
  have ht : U.sheetForm i z a = ⟨(prod9 M).trace,trace_prod9_degree M h⟩ :=
    Subtype.ext ((U.sheetForm_val i z a).trans (U.cochain_maurer i z a))
  rw [map_smul,pieceTop,ContinuousAlternatingMap.smul_apply,ht,realTop_apply,
    ← read_exterior_slots (U.dweights i z a) M h v]
  rfl

theorem sumTop_power (c : ℂ) (v : Fin 18 → Model d) :
    U.sumTop i z c v = evaluate c v (U.mixed i z ^ 9) := by
  let _ := U.sheetsFintype i z
  have hp := U.mixed_ninth i z
  dsimp only at hp
  rw [← hp,map_sum]
  simp only [sumTop,ContinuousAlternatingMap.sum_apply,pieceTop_path]

theorem closed_power (c : ℂ) (x : RealModel d) (v : Fin 18 → RealModel d)
    (hx : complexify d x ∈ (P i).coordinates.domain) :
    (U.traceClosed c).val.val i x v =
      (c * readExterior (complexify d ∘ v) (U.mixed i ⟨_,hx⟩ ^ 9).trace).re := by
  rw [traceClosed_apply,extended_in _ _ _ _ hx,sumTop_power]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
