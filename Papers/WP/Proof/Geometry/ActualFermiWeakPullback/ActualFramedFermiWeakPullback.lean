import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.PhysicalFermiWeakPullback
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Papers.WP.Proof.Spectral.ActualFiniteCutNeumann

/-! The SAME actual quotient representative is pulled back to an actual
framed Fermi cylinder. Only chart containment in the actual domain interior
is needed; the weak derivative is not replaced by a C1 representative. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

def framedFermiWeakGradientX (A : SL(2, ℝ)) (ell : ℝ) (gx gy : Plane → ℂ) : Plane → ℂ :=
  fermiPullbackWeakGradientX ell (moebiusWeakGradientX A⁻¹ gx gy)
    (moebiusWeakGradientY A⁻¹ gx gy)

def framedFermiWeakGradientY (A : SL(2, ℝ)) (ell : ℝ) (gx gy : Plane → ℂ) : Plane → ℂ :=
  fermiPullbackWeakGradientY ell (moebiusWeakGradientX A⁻¹ gx gy)
    (moebiusWeakGradientY A⁻¹ gx gy)

theorem actual_framed_fermi_weak_pullback (A : SL(2, ℝ)) (ell lo hi : ℝ)
    (hell : ell ≠ 0) {Omega : Set Plane} (hOmega : IsOpen Omega)
    (hupper : Omega ⊆ upperPlane)
    (hchart : MapsTo (moebiusPlane A ∘ fermiPlane ell) (openCylinder lo hi) Omega)
    (u gx gy : Plane → ℂ) (hw : WeakGradientOn Omega u gx gy) :
    WeakGradientOn (openCylinder lo hi) ((u ∘ moebiusPlane A) ∘ fermiPlane ell)
      (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy) := by
  have hframe := actual_moebius_weakGradient_transport A⁻¹ hOmega hupper u gx gy hw
  have hsub : physicalFermiStrip ell lo hi ⊆ framedOpenSet A⁻¹ Omega := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    change moebiusPlane (A⁻¹)⁻¹ p ∈ Omega
    rw [inv_inv, ← fermiPlane_physicalFermiInverse ell hell p hp.1]
    exact hchart (physicalFermiInverse_maps_strip ell lo hi hp)
  have hw' := weakGradientOn_mono hsub hframe
  have h := actual_fermi_weakGradient_pullback ell lo hi hell
    (u ∘ moebiusPlane (A⁻¹)⁻¹)
    (moebiusWeakGradientX A⁻¹ gx gy) (moebiusWeakGradientY A⁻¹ gx gy) hw'
  simpa only [inv_inv, framedFermiWeakGradientX, framedFermiWeakGradientY] using h

theorem actual_domain_fermi_weak_pullback (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (C : Set ℍ)
    (hI : (interior C).Nonempty) (A : SL(2, ℝ)) (ell lo hi : ℝ) (hell : ell ≠ 0)
    (hchart : ∀ p ∈ openCylinder lo hi,
      A • fermiPoint p.1 (ell * p.2) ∈ interior C)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy) :
    WeakGradientOn (openCylinder lo hi)
      ((domainPlaneLift Gamma C hI u ∘ moebiusPlane A) ∘ fermiPlane ell)
      (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy) := by
  apply actual_framed_fermi_weak_pullback A ell lo hi hell (planeInterior_isOpen C)
    (fun _ hp => hp.1) ?_ (domainPlaneLift Gamma C hI u) gx gy hw
  intro p hp
  change moebiusPlane A (fermiPlane ell p) ∈ planeInterior C
  rw [show fermiPlane ell p =
    ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im) from rfl,
    moebiusPlane_actual]
  exact ⟨(A • fermiPoint p.1 (ell * p.2)).im_pos, hchart p hp⟩

end WP.V5.Stage1.FermiCollar
