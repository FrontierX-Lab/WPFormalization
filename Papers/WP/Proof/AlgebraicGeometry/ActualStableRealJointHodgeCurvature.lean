import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTopNumber
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeMaurerTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeChainPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSlots

/-! The mixed curvature matrix on the actual Hodge atlas and its ordered ninth power. -/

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

open ExteriorAlgebra Matrix

def dw (a : U.Sheets i z) : Model d →L[ℝ] ℝ :=
  fderiv ℝ (U.weight i z a) z.val

/-- The weight derivative is taken before the holomorphic differential.
The sign and the factor of i are kept in the final normalization. -/
def mixed : RealMat (Model d) :=
  let _ := U.sheetsFintype i z
  ∑ b : U.Sheets i z, slot (U.dw i z b) (U.maurer i z b)

theorem mixed_degree (r s : Fin 4) :
    U.mixed i z r s ∈ ⋀[ℂ]^2 (Model d →L[ℝ] ℂ) := by
  let _ := U.sheetsFintype i z
  simp only [mixed, Matrix.sum_apply, slot, Matrix.of_apply]
  apply Submodule.sum_mem
  intro b _
  have h := U.maurer_degree i z b r s
  rw [exteriorPower,pow_one] at h
  obtain ⟨a,ha⟩ := h
  rw [← ha,holMap_ι,exteriorPower,pow_two]
  exact Submodule.mul_mem_mul ⟨_,rfl⟩ ⟨_,rfl⟩

def edge (a b : U.Sheets i z) : RealMat (Model d) :=
  slot (U.dw i z b) (U.maurer i z b - U.maurer i z a)

theorem edge_sum (a : U.Sheets i z) :
    let _ := U.sheetsFintype i z
    ∑ b, U.edge i z a b = U.mixed i z := by
  let _ := U.sheetsFintype i z
  dsimp only
  have he : ∑ b, U.dw i z b = 0 := U.differential_sum i z
  let L : (Model d →L[ℝ] ℝ) →ₗ[ℝ] (Model d →L[ℝ] ℂ) :=
    { toFun := fun w => Complex.ofRealCLM.comp w
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hw : ∑ b, ι ℂ (Complex.ofRealCLM.comp (U.dw i z b)) = 0 := by
    change ∑ b, ι ℂ (L (U.dw i z b)) = 0
    rw [← map_sum,← map_sum,he,map_zero,map_zero]
  ext r s
  simp only [edge,mixed,Matrix.sum_apply,slot,Matrix.of_apply,Matrix.sub_apply,map_sub,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,zero_mul,sub_zero]

theorem mixed_ninth :
    let _ := U.sheetsFintype i z
    ∑ a : Fin 10 → U.Sheets i z, U.weight i z (a 0) z.val • Chain.path (U.edge i z) a =
      U.mixed i z ^ 9 := by
  let _ := U.sheetsFintype i z
  exact Chain.sum_path (U.edge i z) (U.mixed i z) (U.edge_sum i z) 9
    (fun a => U.weight i z a z.val) (U.partition i z).self_of_nhds

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
