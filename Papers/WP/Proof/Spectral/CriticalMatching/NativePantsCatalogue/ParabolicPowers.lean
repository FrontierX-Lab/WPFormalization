import Papers.WP.Proof.Local.CoreEndsDictionary.PeripheralLift
import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic
import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.ConjugatePeripheralSystem

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsCatalogue
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreEndsDictionary WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups

/-- The actual matrix definition excludes the identity PSL element. -/
theorem parabolic_deck_ne_one (Gamma : SurfaceGroup) (a : Deck Gamma)
    (ha : IsParabolicPSL (a : PSL2)) : a ≠ 1 := by
  intro he
  obtain ⟨A,hA,hpar⟩ := ha
  have hc : A ∈ Subgroup.center SL(2,ℝ) := by
    apply (QuotientGroup.eq_one_iff A).mp
    simpa only [he,OneMemClass.coe_one] using hA
  obtain ⟨r,_hr,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  exact hpar.1 ⟨r,hr⟩

/-- Nonzero integer powers of an actual primitive parabolic remain genuinely
parabolic, with both coherent SL signs and the same effective group retained. -/
theorem primitive_parabolic_zpow (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : primitiveParabolics l.group) (k : ℤ) (hk : k ≠ 0) :
    IsParabolicPSL (l.equivalence (a.val ^ k) : PSL2) := by
  have hne : a.val^k ≠ 1 := by
    intro he
    have hf : IsOfFinOrder (l.equivalence a.val) :=
      isOfFinOrder_iff_zpow_eq_one.mpr ⟨k,hk,by rw [←map_zpow,he,map_one]⟩
    obtain ⟨m,hm,hm1⟩ := hf.exists_pow_eq_one
    have he1 := Gamma.property.2 (l.equivalence a.val) m hm hm1
    exact a.property.1 (l.equivalence.injective (by simpa only [map_one] using he1))
  apply (lift_parabolic_iff Gamma l _ hne).mpr
  obtain ⟨P,delta,q,m,hq,_hm,hform,_hact,_ht,_hp,hroot,_hc⟩ :=
    exists_actual_parabolic_cusp_frame l.group a.val a.property.1 a.property.2.1
  have he : ((a.val^k : l.group) : SL(2,ℝ)) = (delta : SL(2,ℝ))^((m:ℤ)*k) := by
    rw [hroot,Subgroup.coe_zpow,Subgroup.coe_pow,←zpow_natCast,←zpow_mul]
  rw [he]
  exact abs_trace_zpow_of_signed_frame P delta q hq hform _

end WP.V5.Stage1.NativePantsCatalogue
