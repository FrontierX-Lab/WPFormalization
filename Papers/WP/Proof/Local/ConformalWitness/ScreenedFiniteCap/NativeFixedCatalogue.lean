import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FixedSurfaceCatalogue
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.Multiplicity
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The fixed-surface finite-cap catalogue in the original PSL₂ quotient
used by local WP. No Borel comparison between different groups is assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Topology
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.BadCapAnchor WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Stage1.NativeQuotient

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- Actual closed sides in the same quotient underlying the rooted local
law, using the proved coherent-lift point identification. -/
def nativeFiniteWaistDomains : Set (Set (OrbitSurface Γ)) :=
  (fun K=>liftForward Γ l '' K) '' fixedSurfaceFiniteWaistDomains Γ l

/-- The fixed-Γ Borel caps have original finite physical area and their
multiplicity is Borel in the root, for every further subcollection. -/
theorem native_fixed_finite_waist_multiplicity_measurable
    (hArea : area Γ univ=⊤) (Caps : Set (Set (OrbitSurface Γ)))
    (hC : Caps⊆nativeFiniteWaistDomains Γ l) :
    Measurable (capMultiplicity Γ Caps) ∧ ∀ K∈Caps,area Γ K≠⊤ := by
  let e := liftHomeomorph Γ l
  have hClosed (K : Set (OrbitSurface Γ)) (hk : K∈Caps) : IsClosed K := by
    obtain ⟨A,hA,rfl⟩ := hC hk
    exact e.isClosedMap _ (fixedSurfaceFiniteWaistDomains_closed Γ l A hA)
  have hOld : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ=⊤ :=
    (actual_lift_total_area Γ l).trans hArea
  have hCount := (fixedSurfaceFiniteWaistDomains_countable Γ l quotientClassicalGeometry hOld).image
    (fun K=>liftForward Γ l '' K)
  refine ⟨capMultiplicity_measurable_fixed_surface Γ Caps (hCount.mono hC)
    (fun K hK=>(hClosed K hK).measurableSet),?_⟩
  intro K hK
  obtain ⟨A,hA,rfl⟩ := hC hK
  have hm := (actual_lift_area_preserving Γ l).measure_preimage (s:=liftForward Γ l '' A)
    (e.isClosedMap _ (fixedSurfaceFiniteWaistDomains_closed Γ l A hA)).measurableSet.nullMeasurableSet
  have hpre : liftForward Γ l ⁻¹' (liftForward Γ l '' A)=A := preimage_image_eq _ e.injective
  rw [hpre] at hm
  rw [←hm]
  exact fixedSurfaceFiniteWaistDomains_finite_area Γ l A hA

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
