import Papers.WP.Proof.Geometry.CoherentSL.Source
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEmbedded
import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierMonodromy
open Set WP.External.HyperbolicPacking
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S))

local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- The actual carrier inclusion, pulled to the SAME actual SL quotient. -/
def carrierMap (K : Set S.Point) : C(K, OrbitSurface l.group) where
  toFun p := (CoherentLift.sourceIsometry S hc l).symm p.val
  continuous_toFun := (CoherentLift.sourceIsometry S hc l).symm.continuous.comp continuous_subtype_val

theorem carrierMap_basepoint (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K) :
    carrierMap S hc l K ⟨S.project z, hz⟩ = OrbitSurface.projection l.group z := by
  exact (CoherentLift.sourceIsometry S hc l).injective
    ((CoherentLift.sourceIsometry S hc l).apply_symm_apply (S.project z))

/-- Genuine based monodromy of the ACTUAL inclusion. Mathlib's opposite-group
convention is explicit; no arbitrary covering subgroup is selected. -/
def carrierMonodromy (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K) :
    FundamentalGroup K ⟨S.project z, hz⟩ →* l.groupᵐᵒᵖ :=
  (Loops.fundamentalGroupEquiv l.group z).toMonoidHom.comp
    (FundamentalGroup.mapOfEq (carrierMap S hc l K) (carrierMap_basepoint S hc l K z hz))

/-- Literal image subgroup in the SAME actual lifted deck matrices. This
definition asserts no stabilizer or convex-core identification. -/
def carrierDeckGroup (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K) : Subgroup l.group :=
  (carrierMonodromy S hc l K z hz).range.unop

theorem mem_carrierDeckGroup (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (g : l.group) : g ∈ carrierDeckGroup S hc l K z hz ↔
      ∃ c : FundamentalGroup K ⟨S.project z, hz⟩,
        carrierMonodromy S hc l K z hz c = MulOpposite.op g := Iff.rfl

end WP.V5.Stage1.CarrierMonodromy
