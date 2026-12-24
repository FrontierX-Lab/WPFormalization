import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.AreaSurjective
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.OrbitGlobalMetric
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.FiniteGraftProper

/-! A surjective isometry of the canonical orbit map supplies the remaining
global metric fields and the complete original deterministic dictionary. -/
noncomputable section
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CanonicalGraftAtlas GraftRealizationProposal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient

/-- With a surjective isometry for the already fixed canonical orbit map,
all other fields of the original graft realization are obtained canonically. -/
theorem graftDevelopingRealization_of_orbit_isometry (g : GraftedData) (G : GraftMetricRegularity g)
    (hS : Function.Surjective (graftOrbitMap g G))
    (hI :
      let := metricSpaceFromSpecification (canonicalGraftGroup g)
        (quotientGeometrySpecification (canonicalGraftGroup g))
      Isometry (graftOrbitMap g G)) : Nonempty (GraftDevelopingRealization g) := by
  let Γ := canonicalGraftGroup g
  let Q := quotientGeometrySpecification Γ
  let m := metricSpaceFromSpecification Γ Q
  let : MetricSpace (OrbitSurface Γ) := m
  let hP : ProperSpace (OrbitSurface Γ) := quotientClassicalGeometry.proper Γ
  let e : GraftedSurface g G ≃ᵢ OrbitSurface Γ :=
    ⟨Equiv.ofBijective (graftOrbitMap g G) ⟨hI.injective,hS⟩,hI⟩
  have hProper : ProperSpace (GraftedSurface g G) := by
    constructor
    intro x r
    have hC := @ProperSpace.isCompact_closedBall (OrbitSurface Γ) m.toPseudoMetricSpace hP (e x) r
    have hC' : IsCompact (closedBall (e x) r) := by
      rwa [WP.V5.Local.Statements.quotient_native_topology] at hC
    have heCont : Continuous e.symm := by
      have h := e.symm.isometry.continuous
      rwa [WP.V5.Local.Statements.quotient_native_topology] at h
    have h := hC'.image heCont
    have he : e.symm '' closedBall (e x) r = closedBall x r := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        change dist (e.symm z) x ≤ r
        rw [←e.symm_apply_apply x,e.symm.isometry.dist_eq]
        exact hz
      · intro hy
        refine ⟨e y,?_,e.symm_apply_apply y⟩
        simpa only [mem_closedBall,e.isometry.dist_eq] using hy
    exact he ▸ h
  let R : GraftRegularGluing g := ⟨G,fun v => (piece_lipschitz g G v).continuous,hProper,
    graftedArea_locallyFinite g G⟩
  exact ⟨⟨R,canonicalGraftAtlas g,canonicalGraftHolonomyRegularity g,Q,e,
    graftOrbitMap_piece g G,graftOrbitMap_measurePreserving_of_surjective g G hS⟩⟩

/-- Covering every actual quotient point with the original graft triangles
suffices for the full original deterministic realization. -/
theorem graftDevelopingRealization_of_orbit_surjective (g : GraftedData)
    (G : GraftMetricRegularity g) (hS : Function.Surjective (graftOrbitMap g G)) :
    Nonempty (GraftDevelopingRealization g) :=
  graftDevelopingRealization_of_orbit_isometry g G hS (graftOrbitMap_isometry_of_surjective g G hS)

/-- Properness of the original chain geometry supplies the full deterministic
dictionary for the fixed atlas and its actual leaf-fold holonomy. -/
theorem graftDevelopingRealization_of_proper (g : GraftedData)
    (G : GraftMetricRegularity g) (hP : ProperSpace (GraftedSurface g G)) :
    Nonempty (GraftDevelopingRealization g) :=
  graftDevelopingRealization_of_orbit_surjective g G (graftOrbitMap_surjective_of_proper g G hP)

/-- Each finite graft with valid original piece data has a complete
developed realization for its own chain metric, folds, and area. -/
theorem graftFinite_developingRealization (g : GraftedData) [Finite (GraftVertex g)]
    (G : GraftMetricRegularity g)
    (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) :
    Nonempty (GraftDevelopingRealization g) :=
  graftDevelopingRealization_of_proper g G (graftFinite_proper g hP hC G)

end WP.V5.Brownian.BC.GraftDeterministic
