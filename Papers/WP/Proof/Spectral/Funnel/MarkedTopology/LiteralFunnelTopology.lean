import Papers.WP.Proof.Spectral.Funnel.MarkedTopology.ThreeEndedReference
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! Topology of the LITERAL old FunnelOrbit. The complete quotient is the
three-ended sphere, derived from the actual mixed source marking and ONE
actual PSL conjugator, rather than supplied as a model identification field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.ConjugateExponentProof
open WP.V5.Spectral WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

/-- The literal inherited quotient topology of the pre-existing type alias.
No arbitrary topology or alternate surface carrier is supplied. -/
instance funnelOrbitTopology (s : ℝ) : TopologicalSpace (FunnelOrbit s) :=
  inferInstanceAs (TopologicalSpace (WP.Geometry.HyperbolicModel.OrbitSurface
    (twoParabolicSLGroup (2*Real.cosh (s/4)))))

def conjugatePointHomeomorph (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    OrbitSurface Gamma ≃ₜ OrbitSurface Lambda where
  toEquiv := conjugatePointEquiv Gamma Lambda C hC
  continuous_toFun := continuous_conjugatePoint Gamma Lambda C hC
  continuous_invFun := continuous_conjugatePoint Lambda Gamma C⁻¹ (conjugate_map_inverse Gamma Lambda C hC)

def orbitGroupHomeomorph {Gamma Lambda : Subgroup SL(2,ℝ)} (h : Gamma=Lambda) :
    WP.Geometry.HyperbolicModel.OrbitSurface Gamma ≃ₜ WP.Geometry.HyperbolicModel.OrbitSurface Lambda := by
  cases h
  exact Homeomorph.refl _

theorem literal_funnel_three_ended (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i, 0<x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    Nonempty (FunnelOrbit (x 0) ≃ₜ PantsInterior) := by
  obtain ⟨e⟩ := mixed_pants03_homeomorphic R P pants (carrierBoundaryLengths 2 x) rho
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy R P pants x hx rho
  let l := sourceCoherentLiftAtWaist (x 0) (hx 0)
  let ec := orbitGroupHomeomorph (sourceCoherentLiftAtWaist_group (x 0) (hx 0))
  let el := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph (sourceParabolicAtWaist (x 0) (hx 0)) l
  let ep := conjugatePointHomeomorph (BorderedWP.markedImage rho)
    (sourceParabolicAtWaist (x 0) (hx 0)) C hC
  exact ⟨ec.symm.trans (el.trans (ep.symm.trans e))⟩

end WP.V5.Spectral.MarkedTopologyProof
