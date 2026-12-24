import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.Geometry.MarkedParabolicPants.ContinuousMarkedAxialPoint
import Papers.WP.Proof.Geometry.MarkedParabolicPants.MovingKleinCoreInterior

/-! Continuous local motion on the actual represented axes detects when a
prospective boundary axis enters the interior of the original convex core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Topology MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Stage1.MarkedPantsFamilyProposal

theorem actual_representation_axis_point_continues
    {R : CofiniteSurfaceGroup} (rho : Representation R) (b : Deck R.val)
    (ha : IsAxial (rho.hom b)) (z : ℍ) (hz : z ∈ axisSet (rho.hom b)) :
    ∃ p : Representation R → ℍ, ContinuousAt p rho ∧ p rho = z ∧
      ∀ᶠ s in 𝓝 rho, IsAxial (s.hom b) ∧ p s ∈ axisSet (s.hom b) := by
  obtain ⟨A, hA, hEq, hEventually⟩ := exists_continuousAt_axial_SL_lift (rho.hom b) ha
  let B (s : Representation R) : SL(2, ℝ) := A (s.hom b)
  have hC : ContinuousAt (fun s : Representation R => s.hom b) rho :=
    (continuous_representation_evaluation R b).continuousAt
  have hB : ContinuousAt B rho := hA.comp' (f := fun s : Representation R => s.hom b) hC
  have hB₀ : (QuotientGroup.mk (B rho) : PSL2) = rho.hom b := hEq
  obtain ⟨p, hp, hp₀, hpE⟩ := axial_point_continuous_local_in_family hB
    (hB₀.symm ▸ ha) z (by rw [hB₀]; exact hz)
  refine ⟨p, hp, hp₀, ?_⟩
  filter_upwards [hpE, hC.tendsto.eventually hEventually] with s hP hE
  have hBs : (QuotientGroup.mk (B s) : PSL2) = s.hom b := hE
  rwa [hBs] at hP

/-- The joint interior of the actual convex core is open in the original
evaluation topology times the physical upper half-plane. -/
theorem isOpen_actual_representation_coreInterior (R : CofiniteSurfaceGroup) :
    IsOpen {p : Representation R × ℍ | p.2 ∈ interior (coreDomain p.1.hom.range)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨rho, z⟩ hz
  change z ∈ interior (coreDomain rho.hom.range) at hz
  apply actual_core_interior_open_near_parameter
    (Γ := fun r : Representation R => r.hom.range) ?_ hz
  intro x hx
  obtain ⟨g, h⟩ := mem_iUnion.mp hx
  obtain ⟨hAx, hxg⟩ := mem_iUnion.mp h
  obtain ⟨b, hb⟩ := g.property
  have hAx' : IsAxial (rho.hom b) := hb.symm ▸ hAx
  obtain ⟨f, hf, hfx, he⟩ := actual_representation_axis_point_continues rho b hAx' x
    (by rw [hb]; exact hxg)
  refine ⟨f, hf, hfx, he.mono ?_⟩
  intro s hs
  exact mem_iUnion.mpr ⟨⟨s.hom b, ⟨b, rfl⟩⟩, mem_iUnion.mpr ⟨hs.1, hs.2⟩⟩

private def crossingInterior {R : CofiniteSurfaceGroup} (b : Deck R.val) :=
  {r : Representation R | IsAxial (r.hom b) ∧
    ∃ z ∈ axisSet (r.hom b), z ∈ interior (coreDomain r.hom.range)}

private theorem isOpen_crossingInterior {R : CofiniteSurfaceGroup} (b : Deck R.val) :
    IsOpen (crossingInterior b) := by
  rw [isOpen_iff_mem_nhds]
  intro rho hr
  obtain ⟨ha,z,hz,hzi⟩ := hr
  obtain ⟨f,hf,hf₀,hfE⟩ := actual_representation_axis_point_continues rho b ha z hz
  have hPt : ContinuousAt (fun r : Representation R => (r, f r)) rho :=
    continuousAt_id.prodMk hf
  have hNear := hPt.tendsto.eventually
    ((isOpen_actual_representation_coreInterior R).mem_nhds
      (show (rho,f rho) ∈ {p : Representation R × ℍ |
        p.2 ∈ interior (coreDomain p.1.hom.range)} from hf₀.symm ▸ hzi))
  filter_upwards [hNear,hfE] with s hI hs
  exact ⟨hs.1, f s, hs.2, hI⟩

/-- The original positive axial peripheral has all of its physical axis on
the literal convex-core frontier on a Borel set of actual representations. -/
theorem measurableSet_actual_axial_frontier {R : CofiniteSurfaceGroup} (b : Deck R.val) :
    MeasurableSet {rho : Representation R | IsAxial (rho.hom b) ∧
      axisSet (rho.hom b) ⊆ frontier (coreDomain rho.hom.range)} := by
  have hEq : {rho : Representation R | IsAxial (rho.hom b) ∧
      axisSet (rho.hom b) ⊆ frontier (coreDomain rho.hom.range)} =
        {rho | IsAxial (rho.hom b)} ∩ (crossingInterior b)ᶜ := by
    ext rho
    constructor
    · rintro ⟨ha, hF⟩
      refine ⟨ha, ?_⟩
      rintro ⟨_, z, hz, hI⟩
      exact (hF hz).2 hI
    · rintro ⟨ha, hNo⟩
      refine ⟨ha, ?_⟩
      intro z hz
      exact ⟨subset_closure (axisSet_subset_core rho.hom.range (rho.hom b) ⟨b, rfl⟩ ha hz),
        fun hi => hNo ⟨ha,z,hz,hi⟩⟩
  rw [hEq]
  exact (WP.V5.Local.AxisIntersection.measurableSet_isAxial.preimage
    (continuous_representation_evaluation R b).measurable).inter
    (isOpen_crossingInterior b).measurableSet.compl

#print axioms isOpen_actual_representation_coreInterior
#print axioms measurableSet_actual_axial_frontier

end WP.V5.Local.BorderedSource
