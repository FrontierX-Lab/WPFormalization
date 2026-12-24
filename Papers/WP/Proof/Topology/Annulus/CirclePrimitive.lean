import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

abbrev UnitAddCircle := AddCircle (1:ℝ)
abbrev IntegerDeck := AddSubgroup.zmultiples (1:ℝ)

def standardAddLoop : ClosedLoop UnitAddCircle where
  map := ⟨fun t => (t.val : UnitAddCircle),(AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val⟩
  closed := by
    change ((0:ℝ) : UnitAddCircle) = ((1:ℝ) : UnitAddCircle)
    simp only [AddCircle.coe_zero,AddCircle.coe_period]

def unitCover : IsAddQuotientCoveringMap ((↑) : ℝ → UnitAddCircle) IntegerDeck :=
  AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)

def unitDeck : IntegerDeck := ⟨1,by simpa using AddSubgroup.zsmul_mem_zmultiples (1:ℝ) (1:ℤ)⟩

def unitLift : Path (0:ℝ) 1 where
  toFun t := t.val
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

def unitFiber : ((↑) : ℝ → UnitAddCircle) ⁻¹' {standardAddLoop.map 0} := ⟨0,rfl⟩

lemma standardAddLoop_monodromy :
    unitCover.fundamentalGroupToMulOpposite unitFiber (basedClass standardAddLoop) =
      MulOpposite.op (Multiplicative.ofAdd unitDeck) := by
  apply unitCover.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  have hm := unitCover.isCoveringMap.monodromy_eq_of_map_eq
    (γ := (basedClass standardAddLoop).toPath)
    (ex := unitFiber)
    (ey := ⟨1,by
      change ((1:ℝ) : UnitAddCircle) = ((0:ℝ) : UnitAddCircle)
      simp only [AddCircle.coe_zero,AddCircle.coe_period]⟩)
    (Path.Homotopic.Quotient.mk unitLift) (by rfl)
  change (1:ℝ) + 0 = _
  simpa only [add_zero] using (congrArg Subtype.val hm).symm

/-- The genuine once-around loop has no proper positive-power root, detected
by the monodromy of the actual quotient covering ℝ → ℝ/ℤ. -/
theorem standardAddLoop_primitive : IsPrimitiveClass standardAddLoop := by
  intro d m hm he
  have he' := congrArg (unitCover.fundamentalGroupToMulOpposite unitFiber) he
  rw [map_pow,standardAddLoop_monodromy] at he'
  let g : IntegerDeck := (unitCover.fundamentalGroupToMulOpposite unitFiber d).unop.toAdd
  have hg : m • g = unitDeck := by
    exact congrArg (fun z : (Multiplicative IntegerDeck)ᵐᵒᵖ => z.unop.toAdd) he'
  have hg' : (m:ℝ)*g.val = 1 := by
    simpa only [AddSubgroup.coe_nsmul,nsmul_eq_mul,unitDeck] using congrArg Subtype.val hg
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.property
  have hk' : (k:ℝ) = g.val := by simpa only [zsmul_eq_mul,mul_one] using hk
  rw [← hk'] at hg'
  have hInt : (m:ℤ)*k = 1 := by exact_mod_cast hg'
  have hd : (m:ℤ) ∣ 1 := ⟨k,hInt.symm⟩
  have hunit := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hunit with hunit | hunit <;> omega

end WP.Topology.SimpleLoopPrimitive
