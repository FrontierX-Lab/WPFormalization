import Papers.WP.Proof.Geometry.CarrierMonodromy.Paths
import Papers.WP.Proof.Geometry.CarrierMonodromy.Generators
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CarrierMonodromy
open Set WP.External.HyperbolicPacking
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S))

local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

include hc

theorem source_project_smul (g : l.group) (z : ℍ) : S.project (g • z) = S.project z :=
  (CoherentLift.sourceIsometry_projection S hc l (g • z)).symm.trans
    ((congrArg (CoherentLift.sourceIsometry S hc l)
      (OrbitSurface.projection_smul l.group g z)).trans
      (CoherentLift.sourceIsometry_projection S hc l z))

/-- Actual deck translates preserve paths in the literal original preimage. -/
theorem joinedIn_smul (K : Set S.Point) (g : l.group) {x y : ℍ}
    (h : JoinedIn (S.project ⁻¹' K) x y) :
    JoinedIn (S.project ⁻¹' K) (g • x) (g • y) := by
  apply (h.map ((isometry_smul ℍ (g : SL(2, ℝ))).continuous.continuousOn)).mono
  rintro z ⟨w, hw, rfl⟩
  change S.project (g • w) ∈ K
  rw [source_project_smul S hc l]
  exact hw

/-- The literal based image group equals the actual setwise stabilizer of
its actual upstairs PATH component. Connected-component equality requires
separate local path-connectedness and is not silently inferred. -/
theorem carrierDeckGroup_eq_path_stabilizer (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K) :
    carrierDeckGroup S hc l K z hz =
      MulAction.stabilizer l.group (pathComponentIn (S.project ⁻¹' K) z) := by
  ext g
  rw [mem_carrierDeckGroup_iff_joinedIn]
  constructor
  · intro hg
    change g • pathComponentIn (S.project ⁻¹' K) z = pathComponentIn (S.project ⁻¹' K) z
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
      exact hg.trans (joinedIn_smul S hc l K g hy)
    · intro x hx
      refine Set.mem_smul_set.mpr ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
      have hp : JoinedIn (S.project ⁻¹' K) z (g⁻¹ • z) := by
        simpa only [inv_smul_smul] using joinedIn_smul S hc l K g⁻¹ hg.symm
      exact hp.trans (joinedIn_smul S hc l K g⁻¹ hx)
  · intro hg
    have hz' : z ∈ pathComponentIn (S.project ⁻¹' K) z := JoinedIn.refl hz
    have hmem : g • z ∈ g • pathComponentIn (S.project ⁻¹' K) z :=
      Set.mem_smul_set.mpr ⟨z, hz', rfl⟩
    change g • pathComponentIn (S.project ⁻¹' K) z = pathComponentIn (S.project ⁻¹' K) z at hg
    change g • z ∈ pathComponentIn (S.project ⁻¹' K) z
    rw [← hg]
    exact hmem

/-- Genuine bounded generators for that ACTUAL geometric stabilizer of a
finite connected physical network. No arbitrary covering group is a premise. -/
theorem path_stabilizer_generators (N : EmbeddedNetwork.{u,0} S.Point)
    [PreconnectedSpace N.support] (z : ℍ) (hz : S.project z ∈ N.support) :
    ∃ s : Finset l.group,
      Subgroup.closure (s : Set l.group) =
        MulAction.stabilizer l.group (pathComponentIn (S.project ⁻¹' N.support) z) ∧
      s.card ≤ Nat.card N.Edge := by
  rw [← carrierDeckGroup_eq_path_stabilizer S hc l N.support z hz]
  exact carrierDeckGroup_generators S hc l N z hz

end WP.V5.Stage1.CarrierMonodromy
