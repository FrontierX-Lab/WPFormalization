import Papers.WP.Proof.Geometry.ActualCarrierTwoPeriodicLines
import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.CarrierMonodromy.Neighborhood
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

/-! The actual complete-source contact spine is noncyclic because its two
literal period lines upstairs are distinct. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CyclicFaces

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
local notation "π" => OrbitSurface.projection Γ

/-- A contact arc joining two distinct complete lifts supplies both
actual periods to its based carrier at every point of the arc. -/
theorem contact_arc_carrier_not_isCyclic
    (U : Set (OrbitSurface Γ)) (c d : Classes.Primitive Γ) (g h : Γ)
    (hne : axisLift Γ c g ≠ axisLift Γ d h)
    (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ axisLift Γ c g) (h₁ : a ℓ ∈ axisLift Γ d h)
    (hU : Classes.trace Γ c ∪ Classes.trace Γ d ∪ (π ∘ a) '' Icc 0 ℓ ⊆ U)
    (t : ℝ) (ht : t ∈ Icc 0 ℓ) :
    let hz : π (a t) ∈ U := hU (Or.inr ⟨t,ht,rfl⟩)
    ¬ IsCyclic (subregionDeckGroup Γ U (a t) hz) := by
  intro hz
  let u := cutLiftAxis Γ c g
  let v := cutLiftAxis Γ d h
  have hu : range u = axisLift Γ c g := cutLiftAxis_range Γ c g
  have hv : range v = axisLift Γ d h := cutLiftAxis_range Γ d h
  obtain ⟨s,hs⟩ := hu.symm ▸ h₀
  obtain ⟨r,hr⟩ := hv.symm ▸ h₁
  have hImage : a '' Icc 0 ℓ ⊆ π ⁻¹' U := by
    rintro _ ⟨y,hy,rfl⟩
    exact hU (Or.inr ⟨y,hy,rfl⟩)
  have hConn : IsPathConnected (a '' Icc 0 ℓ) :=
    ((convex_Icc 0 ℓ).isPathConnected ⟨0,le_rfl,hℓ.le⟩).image ha
  have hBase : a t ∈ a '' Icc 0 ℓ := ⟨t,ht,rfl⟩
  have hLeft : JoinedIn (π ⁻¹' U) (a t) (u s) := by
    rw [hs]
    exact (hConn.joinedIn _ hBase _ ⟨0,⟨le_rfl,hℓ.le⟩,rfl⟩).mono hImage
  have hRight : JoinedIn (π ⁻¹' U) (a t) (v r) := by
    rw [hr]
    exact (hConn.joinedIn _ hBase _ ⟨ℓ,⟨hℓ.le,le_rfl⟩,rfl⟩).mono hImage
  have hTraceA : π '' range u ⊆ U := by
    rw [hu,projection_axisLift]
    exact (subset_union_left.trans subset_union_left).trans hU
  have hTraceB : π '' range v ⊆ U := by
    rw [hv,projection_axisLift]
    exact (subset_union_right.trans subset_union_left).trans hU
  apply subregionDeckGroup_not_isCyclic_of_two_periodic_lines Γ U (a t) hz
    (cutLiftGenerator Γ c g) (cutLiftGenerator Γ d h) u v
    (cutLiftAxis_isometry Γ c g) (cutLiftAxis_isometry Γ d h)
    (Classes.length Γ c) (Classes.length Γ d) s r (Classes.length_pos Γ c) (Classes.length_pos Γ d)
    (cutLiftGenerator_translates Γ c g) (cutLiftGenerator_translates Γ d h)
    hTraceA hTraceB hLeft hRight
  rwa [hu,hv]

/-- The same compact contact collar has noncyclic monodromy in the complete
source factory, including the returning case with equal projected labels. -/
theorem actual_complete_contact_spine_carrier_not_isCyclic
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (c d : Classes.Primitive Γ) (g h : Γ) (hne : axisLift Γ c g ≠ axisLift Γ d h)
    (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ axisLift Γ c g) (h₁ : a ℓ ∈ axisLift Γ d h)
    (hU : Classes.trace Γ c ∪ Classes.trace Γ d ∪ (π ∘ a) '' Icc 0 ℓ ⊆ N.support)
    (t : ℝ) (ht : t ∈ Icc 0 ℓ) :
    let B := completeBorderedGeometry Γ hFinite
    let l := completeBorderedGeometry_originalMatrixLift Γ hFinite
    let hzN : B.surface.project (a t) ∈ N.support := hU (Or.inr ⟨t,ht,rfl⟩)
    let hzD : B.surface.project (a t) ∈ D.region := interior_subset (D.support_interior hzN)
    ¬ IsCyclic (carrierSubgroup B.surface rfl l D.region (a t) hzD) := by
  intro B l hzN hzD
  have hSpine := carrierDeckGroup_eq_spine_of_fixed_homeomorph B.surface rfl l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) (a t) hzN hzD
  have hDeck : carrierDeckGroup B.surface rfl l N.support (a t) hzN =
      subregionDeckGroup Γ N.support (a t) hzN := by
    ext δ
    rw [mem_carrierDeckGroup_iff_joinedIn,mem_subregionDeckGroup_iff_joinedIn]
    rfl
  have hNC := contact_arc_carrier_not_isCyclic Γ N.support c d g h hne a ha ℓ hℓ h₀ h₁ hU t ht
  unfold carrierSubgroup
  rw [hSpine,hDeck]
  intro hC
  let S := subregionDeckGroup Γ N.support (a t) hzN
  let e := Subgroup.equivMapOfInjective S Γ.subtype Γ.subtype_injective
  let : IsCyclic (S.map Γ.subtype) := hC
  exact hNC (isCyclic_of_injective e.toMonoidHom e.injective)

end WP.Geometry.HyperbolicModel.FiniteCut
