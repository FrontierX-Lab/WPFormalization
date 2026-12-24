import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Carrier
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

/-- A connected ACTUAL carrier containing two distinct ORIGINAL primitive
classes has noncyclic ACTUAL based image group. No noncyclic-carrier theorem,
normalizer class or support-existence result is a premise. -/
theorem carrierDeckGroup_not_isCyclic_of_two_classes
    (S : QuotientSurface.{u}) (hc : S.domain = univ) (C : PrimitiveGeometry.{u,v} S)
    (l : SL2Lift (sourceDeck S)) (N : EmbeddedNetwork.{u,0} S.Point)
    [PreconnectedSpace N.support] (z : ℍ) (hz : S.project z ∈ N.support)
    (γ δ : C.Primitive) (hne : γ ≠ δ) (hγ : C.trace γ ⊆ N.support) (hδ : C.trace δ ⊆ N.support) :
    ¬IsCyclic (CarrierMonodromy.carrierDeckGroup S hc l N.support z hz) := by
  let : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
  let : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
  intro hcyc
  let H := CarrierMonodromy.carrierDeckGroup S hc l N.support z hz
  let : IsCyclic H := hcyc
  let : CommGroup H := IsCyclic.commGroup
  obtain ⟨d, hd, _⟩ := exists_based_primitive_axis S hc C l N z hz γ hγ
  obtain ⟨e, he, _⟩ := exists_based_primitive_axis S hc C l N z hz δ hδ
  let a : H := ⟨d * axisElement S C l γ * d⁻¹, hd⟩
  let b : H := ⟨e * axisElement S C l δ * e⁻¹, he⟩
  have hab : Commute (d * axisElement S C l γ * d⁻¹) (e * axisElement S C l δ * e⁻¹) :=
    congrArg Subtype.val (mul_comm a b)
  exact hne (eq_of_conjugates_commute S C l hc γ δ d e hab)

end WP.V5.Stage1.CarrierAxes
