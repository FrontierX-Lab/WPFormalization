import Papers.WP.Proof.Local.RawRootedFibre.CuspElements

/-! Complete actual peripheral labels and actual cusp-region classes in the
SAME coherent lift. Both primitive orientations remain one cusp class. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.RawFibre.Cusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.RootClosed WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicCusps
variable (Gamma:SurfaceGroup)(l:SL2Lift Gamma.val.group)
local instance cuspClassesSourceDiscrete:DiscreteTopology Gamma.val.group:=Gamma.property.1
local instance cuspClassesSourceFree:IsCancelSMul Gamma.val.group ℍ:=
  native_free_of_torsionFree Gamma.val.group Gamma.property.2
local instance cuspClassesLiftDiscrete:DiscreteTopology l.group:=lift_discrete Gamma.val.group l
local instance cuspClassesLiftFree:IsCancelSMul l.group ℍ:=lift_free Gamma.val.group l

def peripheralClass {n:ℕ}(P:PeripheralSystem Gamma n)(i:Fin n) : ParabolicCuspClass l.group :=
  Quotient.mk (parabolicCuspSetoid l.group) (liftedPeripheral Gamma l P i)

theorem peripheralClass_injective {n:ℕ}(P:PeripheralSystem Gamma n) :
    Function.Injective (peripheralClass Gamma l P) := by
  intro i j he
  by_contra hij
  apply P.distinct i j hij
  obtain ⟨b,hb⟩:∃b:l.group,
      (liftedPeripheral Gamma l P j).val=b*(liftedPeripheral Gamma l P i).val*b⁻¹ ∨
      (liftedPeripheral Gamma l P j).val=b*(liftedPeripheral Gamma l P i).val⁻¹*b⁻¹:=
    (parabolicCuspClass_eq_iff l.group _ _).mp he
  refine ⟨l.equivalence b,?_⟩
  rcases hb with hb|hb
  · left
    simpa only [map_mul,map_inv,liftedPeripheral_project] using congrArg l.equivalence hb
  · right
    simpa only [map_mul,map_inv,liftedPeripheral_project] using congrArg l.equivalence hb

theorem peripheralClass_surjective {n:ℕ}(P:PeripheralSystem Gamma n) :
    Function.Surjective (peripheralClass Gamma l P) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro a
  obtain ⟨hp,hpar⟩:=native_of_primitive_parabolic Gamma l a
  let p:Deck Gamma:=l.equivalence a.val
  obtain ⟨i,b,k,_hk,hpow⟩:∃i b k,k≠0 ∧ p=b*(P.generator i)^k*b⁻¹:=
    (P.complete p).mp hpar
  let d:Deck Gamma:=b*P.generator i*b⁻¹
  have hd:p=d^k:=hpow.trans (map_zpow (MulAut.conj b).toMonoidHom (P.generator i) k)
  have hm:(p:PSL2)∈Subgroup.zpowers (d:PSL2):=
    Subgroup.mem_zpowers_iff.mpr ⟨k,congrArg (fun x:Deck Gamma=>(x:PSL2)) hd.symm⟩
  have he:=WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group d.property
    ((native_primitive_iff_psl Gamma p).mp hp) hm
  refine ⟨i,(parabolicCuspClass_eq_iff l.group _ _).mpr ?_⟩
  refine ⟨l.equivalence.symm b,?_⟩
  rcases he with he|he
  · left
    apply l.equivalence.injective
    simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply,liftedPeripheral_project] using
      (Subtype.ext he:p=d)
  · right
    apply l.equivalence.injective
    have hp':p=b*(P.generator i)⁻¹*b⁻¹:=by
      calc
        p=d⁻¹:=Subtype.ext he
        _=b*(P.generator i)⁻¹*b⁻¹:=by dsimp [d];group
    simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply,liftedPeripheral_project] using hp'

def peripheralCuspEquiv {n:ℕ}(P:PeripheralSystem Gamma n) : Fin n≃ParabolicCuspClass l.group :=
  Equiv.ofBijective (peripheralClass Gamma l P)
    ⟨peripheralClass_injective Gamma l P,peripheralClass_surjective Gamma l P⟩

/-- The representative actually selected by the old cusp-class definition
projects to the ORIGINAL labelled peripheral class, up to its two orientations. -/
theorem peripheralCuspEquiv_representative {n:ℕ}(P:PeripheralSystem Gamma n)(i:Fin n) :
    ∃q:Deck Gamma,
      l.equivalence (cuspClassPrimitive l.group (peripheralCuspEquiv Gamma l P i)).val=
        q*P.generator i*q⁻¹ ∨
      l.equivalence (cuspClassPrimitive l.group (peripheralCuspEquiv Gamma l P i)).val=
        q*(P.generator i)⁻¹*q⁻¹ := by
  have he:(Quotient.mk (parabolicCuspSetoid l.group) (liftedPeripheral Gamma l P i):
      ParabolicCuspClass l.group)=
      Quotient.mk (parabolicCuspSetoid l.group)
        (cuspClassPrimitive l.group (peripheralCuspEquiv Gamma l P i)):=by
    exact (Quotient.out_eq (peripheralCuspEquiv Gamma l P i)).symm
  obtain ⟨q,hq⟩:∃q:l.group,
      (cuspClassPrimitive l.group (peripheralCuspEquiv Gamma l P i)).val=
        q*(liftedPeripheral Gamma l P i).val*q⁻¹ ∨
      (cuspClassPrimitive l.group (peripheralCuspEquiv Gamma l P i)).val=
        q*(liftedPeripheral Gamma l P i).val⁻¹*q⁻¹:=
    (parabolicCuspClass_eq_iff l.group _ _).mp he
  refine ⟨l.equivalence q,?_⟩
  rcases hq with hq|hq
  · left
    simpa only [map_mul,map_inv,liftedPeripheral_project] using congrArg l.equivalence hq
  · right
    simpa only [map_mul,map_inv,liftedPeripheral_project] using congrArg l.equivalence hq

end WP.V5.RawFibre.Cusps
