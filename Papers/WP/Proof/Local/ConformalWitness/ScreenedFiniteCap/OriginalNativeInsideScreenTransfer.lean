import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeInsideScreenEquality

/-! The literal screen of (X.1) transfers on the original rooted WP law. -/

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
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

universe v w

/-- The pointwise actual kept cap count has the original bounded ball
readout. Its expectation and its occurrence probability converge under the
same original WP and IRS laws. -/
theorem actual_wp_native_accepted_cap_count_and_hit_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {j : ℕ} {hStable : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource B 0 (j+3) hStable) (Z : Set (Fin (j+3)))
    (σ : Set (TotalModuli ref.referencePeripheral Z)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact σ) (hσ : MeasurableSet σ)
    (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam)) :
    let N := nativeOpenCapRootCount (fun p =>
      groupInIntrinsicFrickeScreen ref.referencePeripheral Z σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t) j d L
    let μ (i : ℕ) := surfaceRootedWPLaw B (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) ∧
      Tendsto (fun i => ((μ i) {Γ | 0 < N Γ}).toReal)
        atTop (𝓝 ((η {Γ | 0 < N Γ}).toReal)) := by
  obtain ⟨D,_,hBound,hMean,hHit⟩ := actual_wp_intrinsic_fricke_count_and_hit_tendsto_with_retained_bound
    B ref Z σ C hCompact hσ (j+2) d L t hd hL ht lam η hA gs ns hs hpos hg hDensity
  let N := intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t (2*D+L)
  have hCount (Γ : SurfaceGroup) : nativeOpenCapRootCount (fun p =>
      groupInIntrinsicFrickeScreen ref.referencePeripheral Z σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t) j d L Γ = (N Γ : ℝ≥0∞) :=
    native_accepted_cap_root_count_eq_intrinsic_screen ref Z σ Γ
      (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) d L t D ht hBound
  dsimp only
  simpa only [hCount, Nat.cast_pos] using And.intro hMean hHit

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
