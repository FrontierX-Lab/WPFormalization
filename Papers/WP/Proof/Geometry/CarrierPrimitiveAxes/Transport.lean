import Papers.WP.Proof.Geometry.CarrierMonodromy.Stabilizer

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (l : SL2Lift (sourceDeck S))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

include hc l in
/-- A genuine path in the original carrier has an actual upstairs path lift
starting at the specified original lift, pointwise over THAT path. -/
theorem exists_carrier_path_lift (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (p : K) (q : Path (⟨S.project z, hz⟩ : K) p) :
    ∃ (w : ℍ) (F : Path z w), ∀ t, S.project (F t) = (q t).val := by
  let i := CarrierMonodromy.carrierMap S hc l K
  let f := i.comp q.toContinuousMap
  have hf0 : f 0 = OrbitSurface.projection l.group z :=
    (congrArg i q.source).trans (CarrierMonodromy.carrierMap_basepoint S hc l K z hz)
  obtain ⟨F, hF, hF0⟩ := (Loops.projection_isQuotientCoveringMap l.group).isCoveringMap.exists_path_lifts f z hf0
  refine ⟨F 1, { toFun := F, continuous_toFun := F.continuous, source' := hF0, target' := rfl }, fun t => ?_⟩
  exact (congrArg (CoherentLift.sourceIsometry S hc l) (congrFun hF t)).trans
    ((CoherentLift.sourceIsometry S hc l).apply_symm_apply (q t).val)

/-- Every point of an actual continuous upstairs line in the preimage stays
in the SAME based path component, once one point is joined to the base. -/
theorem line_mem_pathComponent (K : Set S.Point) (z : ℍ)
    (a : ℝ → ℍ) (ha : Continuous a) (hK : ∀ t, S.project (a t) ∈ K)
    (hbase : JoinedIn (S.project ⁻¹' K) z (a 0)) (s : ℝ) :
    a s ∈ pathComponentIn (S.project ⁻¹' K) z := by
  refine hbase.trans ⟨{
    toFun := fun t => a ((t : ℝ) * s)
    continuous_toFun := ha.comp (by fun_prop)
    source' := by simp
    target' := by simp }, fun t => hK ((t : ℝ) * s)⟩

/-- An actual period translation along that line belongs to the ACTUAL
carrier image subgroup; the required loop is constructed from joined paths. -/
theorem period_mem_carrierDeckGroup (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (a : ℝ → ℍ) (ha : Continuous a) (hK : ∀ t, S.project (a t) ∈ K)
    (hbase : JoinedIn (S.project ⁻¹' K) z (a 0))
    (g : l.group) (P : ℝ) (hperiod : g • a 0 = a P) :
    g ∈ CarrierMonodromy.carrierDeckGroup S hc l K z hz := by
  apply CarrierMonodromy.mem_carrierDeckGroup_of_joinedIn S hc l K z hz g
  have hp := line_mem_pathComponent S K z a ha hK hbase P
  rw [← hperiod] at hp
  exact hp.trans (CarrierMonodromy.joinedIn_smul S hc l K g hbase).symm

end WP.V5.Stage1.CarrierAxes
