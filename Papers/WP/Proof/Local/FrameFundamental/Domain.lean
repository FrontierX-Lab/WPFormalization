import Papers.WP.Proof.Local.TupleIntegral.FrameHaarCoordinates
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Dirichlet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FrameFundamental
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1

/-- The literal frame fundamental set is an exact measurable fundamental
domain of the same actual PSL group for every measure. -/
theorem frameFundamentalSet_isFundamentalDomain (Gamma : SurfaceGroup) (mu : Measure PSL2) :
    IsFundamentalDomain (Deck Gamma) (frameFundamentalSet Gamma) mu := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  refine IsFundamentalDomain.mk' (measurableSet_frameFundamentalSet Gamma).nullMeasurableSet ?_
  intro h
  obtain ⟨z,hz,hproj⟩ := NativeQuotient.exists_mem_nativeDirichletDomain Gamma (h • UpperHalfPlane.I)
  obtain ⟨a,ha⟩ := (projection_eq_iff Gamma (h • UpperHalfPlane.I) z).mp hproj.symm
  change (a : PSL2) • (h • UpperHalfPlane.I) = z at ha
  have hFD : a • h ∈ frameFundamentalSet Gamma := by
    change ((a : PSL2)*h) • UpperHalfPlane.I ∈ dirichletDomain Gamma
    rw [mul_smul]
    simpa only [ha] using hz
  refine ⟨a,hFD,?_⟩
  intro b hb
  apply IsCancelSMul.right_cancel b a (h • UpperHalfPlane.I)
  have hb' : b • (h • UpperHalfPlane.I) ∈ dirichletDomain Gamma := by
    change (b : PSL2) • (h • UpperHalfPlane.I) ∈ dirichletDomain Gamma
    change ((b : PSL2)*h) • UpperHalfPlane.I ∈ dirichletDomain Gamma at hb
    simpa only [mul_smul] using hb
  have ha' : a • (h • UpperHalfPlane.I) ∈ dirichletDomain Gamma := by
    change (a : PSL2) • (h • UpperHalfPlane.I) ∈ dirichletDomain Gamma
    simpa only [ha] using hz
  apply NativeQuotient.dirichletDomain_injOn Gamma hb' ha'
  exact (projection_smul Gamma b (h • UpperHalfPlane.I)).trans
    (projection_smul Gamma a (h • UpperHalfPlane.I)).symm

theorem frameFundamentalSet_of_lift (Gamma : SurfaceGroup) (_l : SL2Lift (Deck Gamma))
    (mu : Measure PSL2) : IsFundamentalDomain (Deck Gamma) (frameFundamentalSet Gamma) mu :=
  frameFundamentalSet_isFundamentalDomain Gamma mu

/-- The complete original FixedFrameHaarGeometry is now reduced to its ONE
independent fixed-coordinate Haar fact; the fundamental field is proved.
This adds no field or new instance of that remaining Haar fact. -/
theorem fixedFrameHaarGeometry_of_haar (hHaar : Measure.IsHaarMeasure modelFrameHaar) :
    FixedFrameHaarGeometry where
  haar := hHaar
  fundamental Gamma := frameFundamentalSet_isFundamentalDomain Gamma modelFrameHaar

end WP.V5.Local.FrameFundamental
