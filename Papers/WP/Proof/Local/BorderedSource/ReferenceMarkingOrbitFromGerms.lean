import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingPeripheralGerms
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedCurveWord
import Papers.WP.Proof.Local.WeilPetersson.MarkingQuotient

/-! Read the actual marked curve orbit from a geometric quotient gluing
which fixes original puncture germs and matches normalized traversals. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Topology.PlanarJordanBridge (circleParam)

/-- A single normalized geometric gluing with fixed original puncture
germs induces one element of the actual orientation-preserving marking
group carrying the original primitive class to the target. -/
theorem original_reference_geometric_orbit_of_identity_germs
    {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val k)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : WP.V5.Local.WPSource.GeometricMarkingGroup P)
    (a b : PSLAxis R.val)
    (h : WP.Geometry.HyperbolicModel.OrbitSurface l.group ≃ₜ
      WP.Geometry.HyperbolicModel.OrbitSurface l.group)
    (x : ℍ) (hx : ∀ᶠ y in 𝓝 (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group x), h y = y)
    (hEnd : ∀ j : Fin k, ∃ U : Set (FilledPoint l.group),
      IsOpen U ∧ newPoint l.group (peripheralCuspClass R.val l P j) ∈ U ∧
        ∀ y : WP.Geometry.HyperbolicModel.OrbitSurface l.group,
          oldPoint l.group y ∈ U → h y = y)
    (hMatch : ∀ t : unitInterval,
      h (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (a.axis ((t:ℝ)*a.period))) =
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (b.axis ((t:ℝ)*b.period))) :
    ∃ e : M.geometricAut, pslConjugateOrInverse (e.val a.deck) b.deck := by
  obtain ⟨e,F,hLabels,hIso,hπ,hEqui⟩ :=
    original_reference_geometric_marking_of_identity_germs P l h x hx hEnd
  have hGeom : GeometricMarkingChange P e := ⟨hLabels,F,hIso,hEqui⟩
  have hPSL (t : unitInterval) :
      projection R.val (F (a.axis ((t:ℝ)*a.period))) =
        projection R.val (b.axis ((t:ℝ)*b.period)) :=
    congrArg (liftHomeomorph R.val l) ((hπ _).trans (hMatch t))
  obtain ⟨d,hd⟩ := original_reference_axis_word_conjugate_of_marked_traversal R.val l a b F e hEqui hPSL
  refine ⟨⟨e,(M.geometric_mem e).mpr hGeom⟩,d⁻¹,Or.inl ?_⟩
  change b.deck = d⁻¹ * e a.deck * (d⁻¹)⁻¹
  rw [hd]
  group

/-- The same marked orbit readout accepts an arbitrary homeomorphism of
the separating circle in the geometric gluing. -/
theorem original_reference_geometric_orbit_of_reparametrized_identity_germs
    {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val k)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : WP.V5.Local.WPSource.GeometricMarkingGroup P)
    (a b : PSLAxis R.val)
    (h : WP.Geometry.HyperbolicModel.OrbitSurface l.group ≃ₜ
      WP.Geometry.HyperbolicModel.OrbitSurface l.group)
    (x : ℍ) (hx : ∀ᶠ y in 𝓝 (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group x), h y = y)
    (hEnd : ∀ j : Fin k, ∃ U : Set (FilledPoint l.group),
      IsOpen U ∧ newPoint l.group (peripheralCuspClass R.val l P j) ∈ U ∧
        ∀ y : WP.Geometry.HyperbolicModel.OrbitSurface l.group,
          oldPoint l.group y ∈ U → h y = y)
    (C : Metric.sphere (0:ℂ) 1 ≃ₜ Metric.sphere (0:ℂ) 1)
    (hMatch : ∀ (t : unitInterval) (u : ℝ), C (circleParam (t:ℝ)) = circleParam u →
      h (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (a.axis ((t:ℝ)*a.period))) =
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (b.axis (u*b.period))) :
    ∃ e : M.geometricAut, pslConjugateOrInverse (e.val a.deck) b.deck := by
  obtain ⟨e,F,hLabels,hIso,hπ,hEqui⟩ :=
    original_reference_geometric_marking_of_identity_germs P l h x hx hEnd
  have hGeom : GeometricMarkingChange P e := ⟨hLabels,F,hIso,hEqui⟩
  have hPSL (t : unitInterval) (u : ℝ) (hu : C (circleParam (t:ℝ)) = circleParam u) :
      projection R.val (F (a.axis ((t:ℝ)*a.period))) =
        projection R.val (b.axis (u*b.period)) :=
    congrArg (liftHomeomorph R.val l) ((hπ _).trans (hMatch t u hu))
  exact ⟨⟨e,(M.geometric_mem e).mpr hGeom⟩,
    original_reference_axis_word_orbit_of_circle_reparametrization R.val l a b F e hEqui C hPSL⟩

end WP.V5.Local.BorderedSource
