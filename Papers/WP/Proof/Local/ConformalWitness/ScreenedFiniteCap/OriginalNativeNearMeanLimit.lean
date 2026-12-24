import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearCompactRemoval
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeCapFrickeExhaustion
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ScreenedMeanLimit

/-! Removing the compact screen for the original closed near-waist
count of each fixed actual cap type and positive length interval. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.FiniteCuspCap

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W₀) {j : ℕ} (hsCap : WP.Stable 0 (j+3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W₀.typeData 0 (j+3) hsCap)
local notation "Z" => oneWaistFace (j+2)

/-- Under the actual planar infinite-area limiting law, uniform removal
of the original compact omitted event yields the genuine unscreened
fixed-type nearby cap mean. -/
theorem actual_wp_native_near_cap_count_mean_tendsto
    (J : JointBorderedTypeSource (S.typeSource 0 (j+3) hsCap) Z)
    [T2Space (TotalModuli R Z)] [LocallyCompactSpace (TotalModuli R Z)]
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (D : Set K) (g m : ℕ), Nonempty (PairModel K D g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L r : ℝ) (hd : 0 < d) (hL : 0 < L) (hr : 0 ≤ r) :
    let N := nativeNearbyCapCount (fun _ => True) j d L r
    let μ (i : ℕ) := surfaceRootedWPLaw SB (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨σ,hMono,hSets,hExhaust,hSmall⟩ := actual_wp_native_near_offFricke_uniform_small
    hc W₀ S gs ns hs j d L r hL.le hr hg lam hlam hDensity hsCap J
  let N := nativeNearbyCapCount (fun _ => True) j d L r
  let μ (m : ℕ) := surfaceRootedWPLaw SB (gs m) (ns m) (hs m)
  let A₀ (i : ℕ) := nativeNearbyCapCount (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r
  let U (m : ℕ) := ∫⁻ Γ, N Γ ∂μ m
  let M (i m : ℕ) := ∫⁻ Γ, A₀ i Γ ∂μ m
  let V (i : ℕ) := ∫⁻ Γ, A₀ i Γ ∂η
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W₀.typeData 0 (j+3) hsCap)
  have hMeas (i : ℕ) : Measurable (A₀ i) := measurable_nativeNearbyCapCount _
    (measurableSet_groupInIntrinsicFrickeScreen R Z (σ i) b hb (hSets i).2) j d L r
  have hMon : Monotone A₀ := by
    intro i i' hi Γ
    exact nativeNearbyCapCount_mono (groupInIntrinsicFrickeScreen_mono R Z (hMono hi)) j d L r Γ
  have hSup : (∫⁻ Γ, N Γ ∂η) = ⨆ i, V i := by
    calc
      (∫⁻ Γ, N Γ ∂η) = ∫⁻ Γ, ⨆ i, A₀ i Γ ∂η := by
        apply lintegral_congr_ae
        filter_upwards [hGeo] with Γ hΓ
        exact native_nearby_cap_count_eq_sup_compact_fricke W₀ hsCap Γ
          (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2)
          hΓ.1 hΓ.2 σ hMono hExhaust d L r
      _ = _ := lintegral_iSup hMeas hMon
  change Tendsto U atTop (𝓝 (∫⁻ Γ, N Γ ∂η))
  rw [hSup]
  refine tendsto_cap_mean_of_vanishing_screen_omission U M V (fun i => ?_) (fun i => ?_) ?_
  · exact actual_wp_native_near_accepted_cap_count_mean_tendsto SB (W₀.typeData 0 (j+3) hsCap)
      Z (σ i) C (hSets i).1 (hSets i).2 d L 0 r hd hL le_rfl hr lam η hA gs ns hs hpos hg hDensity
  · exact Filter.Eventually.of_forall fun m => lintegral_mono fun Γ =>
      (nativeNearbyCapCount_screen_bounds (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ).1
  · intro ε hε
    obtain ⟨i,hi⟩ := Filter.Eventually.exists (hSmall ε hε)
    refine ⟨i,?_⟩
    filter_upwards [hi] with m hm
    have h := lintegral_mono (μ := μ m) fun Γ =>
      (nativeNearbyCapCount_screen_bounds (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ).2
    rw [lintegral_add_left (hMeas i)] at h
    exact h.trans (add_le_add_right hm.le _)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
