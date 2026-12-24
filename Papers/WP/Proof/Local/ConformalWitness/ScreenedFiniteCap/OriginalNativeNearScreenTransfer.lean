import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearScreenEquality

/-! The X.1 literal near-waist kept cap count transfers in the original
rooted WP and IRS laws, including the closed distance threshold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

universe v w

/-- No proximity test on a chosen interior point appears in the original
accepted near-waist mean. The true closed waist distance determines it. -/
theorem actual_wp_native_near_accepted_cap_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {j : ℕ} {hStable : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource B 0 (j+3) hStable) (Z : Set (Fin (j+3)))
    (σ : Set (TotalModuli ref.referencePeripheral Z)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact σ) (hσ : MeasurableSet σ)
    (d L t r : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam)) :
    let N := nativeNearbyAcceptedCapCount ref Z σ d L r
    let μ (i : ℕ) := surfaceRootedWPLaw B (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨ε,hε,hLog,hMean⟩ := actual_wp_nearby_intrinsic_fricke_screen_count_mean_tendsto B ref Z σ C
    hCompact hσ (j+2) d L t r hd hL ht hr lam η hA gs ns hs hpos hg hDensity
  let N := nearbyIntrinsicFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t r ε
  have hCount (Γ : SurfaceGroup) : nativeNearbyAcceptedCapCount ref Z σ d L r Γ = (N Γ : ℝ≥0∞) :=
    native_nearby_accepted_cap_count_eq_intrinsic_screen ref Z σ Γ
      (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) d L t r ε ht hε hLog
  dsimp only
  simpa only [hCount] using hMean

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
