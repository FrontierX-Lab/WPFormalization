import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCapRootOmissionMean
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeInsideScreenTransfer
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeCapFrickeExhaustion
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ScreenedMeanLimit

/-! Removing the two screens for the original cap roots of each
fixed actual cap type and positive length interval. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.External.ShortFillingGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W₀) {j : ℕ} (hsCap : WP.Stable 0 (j+3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W₀.typeData 0 (j+3) hsCap)
local notation "Z" => oneWaistFace (j+2)

/-- On the same physical planar infinite-area limiting surface, both
original prelimit omissions tend to zero and the kept caps exhaust the
actual fixed-type rooted count. -/
theorem actual_wp_native_cap_root_count_mean_tendsto
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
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
    (d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L) :
    let N := nativeOpenCapRootCount (fun _ => True) j d L
    let μ (i : ℕ) := surfaceRootedWPLaw SB (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨σ,hMono,hSets,hExhaust,hSmall⟩ := actual_wp_native_cap_root_omissions_uniform_small
    T MI W₀ S C gs ns hs hg lam hlam hDensity j d L hL hsCap J
  let N := nativeOpenCapRootCount (fun _ => True) j d L
  let μ (m : ℕ) := surfaceRootedWPLaw SB (gs m) (ns m) (hs m)
  let P₀ (i : ℕ) (t : ℝ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen R Z (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
  let A₀ (i : ℕ) := nativeOpenCapRootCount (P₀ i i) j d L
  let U (m : ℕ) := ∫⁻ Γ, N Γ ∂μ m
  let M (i m : ℕ) := ∫⁻ Γ, A₀ i Γ ∂μ m
  let V (i : ℕ) := ∫⁻ Γ, A₀ i Γ ∂η
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W₀.typeData 0 (j+3) hsCap)
  have hMask (i : ℕ) (t : ℝ) : MeasurableSet {p | P₀ i t p} :=
    ((measurableSet_groupInIntrinsicFrickeScreen R Z (σ i) b hb (hSets i).2).preimage
      measurable_waistSideGroup).inter
      (measurableSet_waistSideDeepCusp.preimage (measurable_id.prodMk (measurable_const (a := t)))).compl
  have hMeas (i : ℕ) : Measurable (A₀ i) := measurable_nativeOpenCapRootCount _ (hMask i i) j d L
  have hMark {i i' : ℕ} (hi : i ≤ i') {t t' : ℝ} (ht : t ≤ t') (p : WaistSideRoot) :
      P₀ i t p → P₀ i' t' p := fun h =>
    ⟨groupInIntrinsicFrickeScreen_mono R Z (hMono hi) _ h.1,not_waistSideDeepCusp_mono ht _ h.2⟩
  have hMon : Monotone A₀ := by
    intro i i' hi Γ
    exact nativeOpenCapRootCount_mono (hMark hi (Nat.cast_le.mpr hi)) j d L Γ
  have hSup : (∫⁻ Γ, N Γ ∂η) = ⨆ i, V i := by
    calc
      (∫⁻ Γ, N Γ ∂η) = ∫⁻ Γ, ⨆ i, A₀ i Γ ∂η := by
        apply lintegral_congr_ae
        filter_upwards [hGeo] with Γ hΓ
        exact native_cap_root_count_eq_sup_compact_fricke_depth W₀ hsCap Γ
          (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2)
          hΓ.1 hΓ.2 σ hMono hExhaust d L
      _ = _ := lintegral_iSup hMeas hMon
  change Tendsto U atTop (𝓝 (∫⁻ Γ, N Γ ∂η))
  rw [hSup]
  refine tendsto_cap_mean_of_vanishing_screen_omission U M V (fun i => ?_) (fun i => ?_) ?_
  · exact (actual_wp_native_accepted_cap_count_and_hit_tendsto SB (W₀.typeData 0 (j+3) hsCap)
      Z (σ i) C (hSets i).1 (hSets i).2 d L i hd hL (Nat.cast_nonneg i) lam η hA gs ns hs hpos hg hDensity).1
  · exact Filter.Eventually.of_forall fun m => lintegral_mono fun Γ =>
      (nativeOpenCapRootCount_screen_bounds (P₀ i i) j d L Γ).1
  · intro ε hε
    obtain ⟨i,hi⟩ := Filter.Eventually.exists (hSmall ε hε)
    obtain ⟨t,ht⟩ := Filter.Eventually.exists hi
    obtain ⟨q,hq⟩ := exists_nat_ge t
    let n := max i q
    have hin : i ≤ n := le_max_left _ _
    have htn : t ≤ (n : ℝ) := hq.trans (Nat.cast_le.mpr (le_max_right _ _))
    refine ⟨n,?_⟩
    filter_upwards [ht] with m hm
    have h := lintegral_mono (μ := μ m) fun Γ =>
      (nativeOpenCapRootCount_screen_bounds (P₀ n n) j d L Γ).2.trans
        (add_le_add_right (nativeOpenCapRootCount_mono
          (fun p h => fun hp => h (hMark hin htn p hp)) j d L Γ) _)
    rw [lintegral_add_left (hMeas n)] at h
    exact h.trans (add_le_add_right hm.le _)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
