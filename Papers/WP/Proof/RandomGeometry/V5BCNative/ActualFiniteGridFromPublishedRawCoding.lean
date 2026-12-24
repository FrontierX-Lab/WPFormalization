import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridFromPublishedCoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourRawCodingLimit

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure WP.External WP.External.HyperbolicPacking

universe u v w
variable {P₀ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P₀}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {F : ClassicalFiniteGeometrySource}

/-- The original signed step contour law in Budd–Curien Theorem 24
supplies the coupled finite WP leaf grids. The passage to continuous
observations and the proxy identification use the same normalized snake. -/
theorem bcFiniteCoupledLeafGridSources_of_published_raw_coding_weak
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
    (dict : ∀ k, ClassicalFiniteWPDictionary B (k+1) (hs k) (U.typeData 0 ((k+1)+2) (hs k)) F)
    (hPublished : PublishedBrownianMinimumDistanceLaw)
    (hInterior : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => e u) i → IsLocalMin (fun u : I => e u) j → e i ≠ e j))
    (hWeak :
      let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
      let E (code : LifetimeLabelPaths) := originalBCContourHeightScale • code.1
      let Z (code : LifetimeLabelPaths) := (2*cWP) • code.2
      Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
        (actualRawCodingObservation (n+1))) atTop
          (𝓝 (normalizedFiniteSnakeLaw.map (originalRawCodingLimit E Z)))) :
    BCFiniteCoupledLeafGridSources F normalizedFiniteSnakeLaw := by
  exact bcFiniteCoupledLeafGridSources_of_published_coding_weak U hRelabel hs dict hPublished hInterior
    (actual_bc24_observation_weak_of_raw normalizedFiniteSnakeLaw hWeak)

end WP.V5.Brownian.BC
