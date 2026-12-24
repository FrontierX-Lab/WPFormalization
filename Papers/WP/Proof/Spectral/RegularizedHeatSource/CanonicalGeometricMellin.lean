import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSourceObservables
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantGeometric

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.DetectorProof
open WP.V5.Stage1.OrbitalGaussian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- The initial Mellin integral of the true regularized heat with its
genuine constant mode removed. Its convergence domain is proved below. -/
def canonicalWpGeometricMellinIntegral {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (w : ℂ) : ℂ :=
    (Complex.Gamma w)⁻¹ * ∫ t in Ioi (0:ℝ),
      (t:ℂ)^(w-1)*(canonicalWpRegularizedHeat W hGraph E X (t:ℂ)-1)

theorem actualWpGeometricMellinIntegral_eq_canonical {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (w : ℂ) :
    actualWpGeometricMellinIntegral W hGraph E hE X w =
      canonicalWpGeometricMellinIntegral W hGraph E X w := by
  simp only [actualWpGeometricMellinIntegral, canonicalWpGeometricMellinIntegral,
    actualWpRegularizedHeat_eq_canonical W hGraph E hE]

include hE in
theorem canonical_wp_geometric_mellin_initial {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (w : ℂ) (hw : 1<w.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*(canonicalWpRegularizedHeat W hGraph E X (t:ℂ)-1)) (Ioi 0) ∧
      canonicalWpGeometricMellinIntegral W hGraph E X w =
        (surfaceArea g n:ℂ) * ((Complex.Gamma w)⁻¹ * ∫ t in Ioi (0:ℝ),
          (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ)) +
        (w*orientedOrbitalHeatMellin (sourceLift W g n hs X).group w-1)/Complex.Gamma (1+w) := by
  simpa only [actualWpRegularizedHeat_eq_canonical, actualWpGeometricMellinIntegral_eq_canonical] using
    actual_wp_geometric_mellin_initial W hGraph E hE hs X w hw

include hE in
theorem canonical_wp_geometric_mellin_continuation {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    IsOpen geometricMellinDomain ∧ IsPreconnected geometricMellinDomain ∧
      (0:ℂ) ∈ geometricMellinDomain ∧ (1:ℂ) ∉ geometricMellinDomain ∧
      {w : ℂ | 1 < w.re} ⊆ geometricMellinDomain ∧
      DifferentiableOn ℂ (actualWpGeometricMellinContinuation W X) geometricMellinDomain ∧
      ∀ w : ℂ, 1<w.re →
        actualWpGeometricMellinContinuation W X w = canonicalWpGeometricMellinIntegral W hGraph E X w := by
  simpa only [actualWpRegularizedHeat_eq_canonical, actualWpGeometricMellinIntegral_eq_canonical] using
    actual_wp_geometric_mellin_continuation W hGraph E hE hs X

end WP.V5.Stage1.RegularizedHeat
