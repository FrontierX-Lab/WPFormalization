import Papers.WP.Proof.Geometry.CarrierMonodromy.Image

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierMonodromy
open Set WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S))

local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- A genuine original carrier loop and its genuine upstairs lift compute
exactly the previously defined based monodromy. -/
theorem carrierMonodromy_of_lift (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (g : l.group) (q : Path (⟨S.project z, hz⟩ : K) ⟨S.project z, hz⟩)
    (F : Path z (g • z)) (hF : ∀ t, S.project (F t) = (q t).val) :
    carrierMonodromy S hc l K z hz (FundamentalGroup.fromPath ⟦q⟧) = MulOpposite.op g := by
  let i := carrierMap S hc l K
  let he := carrierMap_basepoint S hc l K z hz
  have hpath : (q.map i.continuous).cast he.symm he.symm = Loops.projectedLoop l.group g F := by
    ext t
    apply (CoherentLift.sourceIsometry S hc l).injective
    change (CoherentLift.sourceIsometry S hc l) (i (q t)) = S.project (F t)
    exact ((CoherentLift.sourceIsometry S hc l).apply_symm_apply _).trans (hF t).symm
  have hmap : FundamentalGroup.mapOfEq i he (FundamentalGroup.fromPath ⟦q⟧) =
      Loops.projectedLoopClass l.group g F := by
    rw [FundamentalGroup.mapOfEq_apply]
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) i).cast he.symm he.symm =
      Path.Homotopic.Quotient.mk (Loops.projectedLoop l.group g F)
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun p => (Path.Homotopic.Quotient.mk p)) hpath
  change Loops.fundamentalGroupEquiv l.group z
    (FundamentalGroup.mapOfEq i he (FundamentalGroup.fromPath ⟦q⟧)) = _
  rw [hmap]
  exact Loops.fundamentalGroupEquiv_projectedLoop l.group g F

/-- A path in the literal preimage of the carrier proves membership in the
actual image subgroup. This is not a selected group carrying assumption. -/
theorem mem_carrierDeckGroup_of_joinedIn (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (g : l.group) (h : JoinedIn (S.project ⁻¹' K) z (g • z)) :
    g ∈ carrierDeckGroup S hc l K z hz := by
  let F := h.somePath
  have hend : S.project (g • z) = S.project z := by
    exact (CoherentLift.sourceIsometry_projection S hc l (g • z)).symm.trans
      ((congrArg (CoherentLift.sourceIsometry S hc l)
        (OrbitSurface.projection_smul l.group g z)).trans
        (CoherentLift.sourceIsometry_projection S hc l z))
  have hproj : Continuous S.project :=
    (CoherentLift.sourceIsometry S hc l).continuous.comp (OrbitSurface.continuous_projection l.group)
  let q : Path (⟨S.project z, hz⟩ : K) ⟨S.project z, hz⟩ := {
    toFun := fun t => ⟨S.project (F t), h.somePath_mem t⟩
    continuous_toFun := ((hproj.comp F.continuous).subtype_mk _)
    source' := Subtype.ext (congrArg S.project F.source)
    target' := Subtype.ext ((congrArg S.project F.target).trans hend) }
  exact (mem_carrierDeckGroup S hc l K z hz g).mpr
    ⟨FundamentalGroup.fromPath ⟦q⟧, carrierMonodromy_of_lift S hc l K z hz g q F (fun _ => rfl)⟩

/-- Conversely, every element of the actual image is reached by an actual
upstairs path staying in the literal original carrier preimage. -/
theorem joinedIn_of_mem_carrierDeckGroup (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (g : l.group) (hg : g ∈ carrierDeckGroup S hc l K z hz) :
    JoinedIn (S.project ⁻¹' K) z (g • z) := by
  obtain ⟨c, hcg⟩ := (mem_carrierDeckGroup S hc l K z hz g).mp hg
  induction c using Quotient.ind with
  | _ q =>
    let i := carrierMap S hc l K
    let f := i.comp q.toContinuousMap
    have hf0 : f 0 = OrbitSurface.projection l.group z :=
      (congrArg i q.source).trans (carrierMap_basepoint S hc l K z hz)
    let cov := (Loops.projection_isQuotientCoveringMap l.group).isCoveringMap
    obtain ⟨F, hF, hF0⟩ := cov.exists_path_lifts f z hf0
    have hF1 : OrbitSurface.projection l.group (F 1) = OrbitSurface.projection l.group z :=
      (congrFun hF 1).trans ((congrArg i q.target).trans (carrierMap_basepoint S hc l K z hz))
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff l.group z (F 1)).mp hF1.symm
    let P : Path z (b • z) := {
      toFun := F
      continuous_toFun := F.continuous
      source' := hF0
      target' := hb.symm }
    have hP : ∀ t, S.project (P t) = (q t).val := by
      intro t
      exact (congrArg (CoherentLift.sourceIsometry S hc l) (congrFun hF t)).trans
        ((CoherentLift.sourceIsometry S hc l).apply_symm_apply (q t).val)
    have hcb := carrierMonodromy_of_lift S hc l K z hz b q P hP
    have hbg : b = g := MulOpposite.op_injective (hcb.symm.trans hcg)
    subst b
    refine ⟨P, fun t => ?_⟩
    change S.project (P t) ∈ K
    rw [hP t]
    exact (q t).property

/-- Exact based image criterion, proved for the SAME original source and
upstairs carrier set. No connected-component/stabilizer equality is asserted. -/
theorem mem_carrierDeckGroup_iff_joinedIn (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)
    (g : l.group) : g ∈ carrierDeckGroup S hc l K z hz ↔
      JoinedIn (S.project ⁻¹' K) z (g • z) :=
  ⟨joinedIn_of_mem_carrierDeckGroup S hc l K z hz g,
    mem_carrierDeckGroup_of_joinedIn S hc l K z hz g⟩

end WP.V5.Stage1.CarrierMonodromy
