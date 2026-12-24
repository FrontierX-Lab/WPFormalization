import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearMeanLimit
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeInsideMeanLimit
import Papers.WP.Proof.Local.ActualJointPlanarFamily.Planar

/-! The same original planar and infinite-area density law carries both
fixed-type cap means of X.1 for every positive length interval. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls
open WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.Topology.StandardOrientable

/-- Both unscreened fixed-type means converge under the same original WP
and IRS laws. Planarity and infinite area of the limit are proved by the
original full-window argument for this same law. -/
theorem exists_same_actual_wp_x1_cap_means
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W₀ : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W₀)
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0 < lam)
    {j : ℕ} (hsCap : WP.Stable 0 (j+3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j+3) hsCap) (oneWaistFace (j+2)))
    [T2Space (TotalModuli (W₀.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))]
    [LocallyCompactSpace (TotalModuli (W₀.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))] :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB C lam (unframedQuotientLaw C η) ∧
      ∀ (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i)),
      (∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0) →
      Tendsto gs atTop atTop →
      Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam) →
      ∀ d L r : ℝ, 0 < d → 0 < L → 0 ≤ r →
        let U := nativeOpenCapRootCount (fun _ => True) j d L
        let N := nativeNearbyCapCount (fun _ => True) j d L r
        let μ (i : ℕ) := surfaceRootedWPLaw SB (gs i) (ns i) (hs i)
        Tendsto (fun i => ∫⁻ Γ, U Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, U Γ ∂η)) ∧
        Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨η,hη,_,hIRS,_,hA,_,_,hGeo⟩ :=
    WP.V5.Local.JointPlanarFamily.exists_same_actual_planar_infinite_annealed_quenched A T AC SB W₀ MI S C lam hlam
  let : IsProbabilityMeasure η := hη
  have hSurface : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (D : Set K) (g m : ℕ), Nonempty (PairModel K D g m) → g = 0 :=
    hGeo.mono (fun _ h => ⟨h.2,h.1⟩)
  refine ⟨η,hη,hIRS,hA,?_⟩
  intro gs ns hs hpos hg hDensity d L r hd hL hr
  exact ⟨actual_wp_native_cap_root_count_mean_tendsto W₀ S hsCap T MI J C η lam hlam hA
      hSurface gs ns hs hpos hg hDensity d L hd hL.le,
    actual_wp_native_near_cap_count_mean_tendsto W₀ S hsCap J C η lam hlam hA
      hSurface gs ns hs hpos hg hDensity d L r hd hL hr⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
