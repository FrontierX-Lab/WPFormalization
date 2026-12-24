import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Papers.WP.Proof.Geometry.CuspClassDeformations
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex

/-! Primitive/parabolic transport along the SAME coherent SL subgroup.
The full inverse-image subgroup containing -I is never substituted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.RawFibre.Cusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicUnfold
open WP.Geometry.HyperbolicCusps
variable (Gamma:SurfaceGroup)(l:SL2Lift Gamma.val.group)
local instance cuspSourceDiscrete:DiscreteTopology Gamma.val.group:=Gamma.property.1
local instance cuspSourceFree:IsCancelSMul Gamma.val.group ℍ:=
  native_free_of_torsionFree Gamma.val.group Gamma.property.2
local instance cuspLiftDiscrete:DiscreteTopology l.group:=lift_discrete Gamma.val.group l
local instance cuspLiftFree:IsCancelSMul l.group ℍ:=lift_free Gamma.val.group l

theorem primitive_sl_of_native (p:Deck Gamma)(hp:IsPrimitiveDeck Gamma p) :
    l.equivalence.symm p≠1 ∧
      ∀a:l.group,∀m:ℕ,2 ≤ m →a^m≠l.equivalence.symm p := by
  constructor
  · intro he
    apply hp.1
    simpa only [map_one,MulEquiv.apply_symm_apply] using congrArg l.equivalence he
  · intro a m hm he
    apply hp.2 (l.equivalence a) m hm
    rw [←map_pow,he,MulEquiv.apply_symm_apply]

theorem primitive_native_of_sl (a:l.group)
    (ha:a≠1 ∧ ∀b:l.group,∀m:ℕ,2 ≤ m →b^m≠a) :
    IsPrimitiveDeck Gamma (l.equivalence a) := by
  constructor
  · intro he
    exact ha.1 (l.equivalence.injective (by simpa only [map_one] using he))
  · intro b m hm he
    apply ha.2 (l.equivalence.symm b) m hm
    apply l.equivalence.injective
    simpa only [map_pow,MulEquiv.apply_symm_apply] using he

theorem parabolic_trace_in_lift (a:l.group)
    (ha:IsParabolicPSL (l.equivalence a:PSL2)) :
    |Matrix.trace (a:SL(2,ℝ)).val|=2 := by
  apply le_antisymm _ (WP.Geometry.HyperbolicModel.FreeLoops.abs_trace_ge_two l.group a)
  apply le_of_not_gt
  intro hh
  apply WP.V5.Local.CuspLabels.parabolic_not_axial ha
  rw [←l.projects a]
  exact (isAxial_mk_iff (a:SL(2,ℝ))).mpr hh

def liftedPeripheral {n:ℕ}(P:PeripheralSystem Gamma n)(i:Fin n) : primitiveParabolics l.group :=
  ⟨l.equivalence.symm (P.generator i),by
    obtain ⟨hne,hprim⟩:=primitive_sl_of_native Gamma l (P.generator i) (P.primitive i)
    exact ⟨hne,parabolic_trace_in_lift Gamma l _ (by
      simpa only [MulEquiv.apply_symm_apply] using P.parabolic i),hprim⟩⟩

@[simp] theorem liftedPeripheral_project {n:ℕ}(P:PeripheralSystem Gamma n)(i:Fin n) :
    l.equivalence (liftedPeripheral Gamma l P i).val=P.generator i :=
  l.equivalence.apply_symm_apply _

theorem native_of_primitive_parabolic (a:primitiveParabolics l.group) :
    IsPrimitiveDeck Gamma (l.equivalence a.val) ∧
      IsParabolicPSL (l.equivalence a.val:PSL2) := by
  have hp:=primitive_native_of_sl Gamma l a.val ⟨a.property.1,a.property.2.2⟩
  refine ⟨hp,primitive_trace_two_parabolic ?_ (a.val:SL(2,ℝ)) (l.projects a.val) a.property.2.1⟩
  intro he
  exact hp.1 (Subtype.ext he)

end WP.V5.RawFibre.Cusps
