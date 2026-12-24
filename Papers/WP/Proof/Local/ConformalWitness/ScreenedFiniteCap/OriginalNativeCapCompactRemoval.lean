import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeRootTight
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeCountMean

/-! Uniform compact Fricke removal for the actual original Borel root count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Classical ENNReal Topology BigOperators UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.SurfaceRooting WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.ParabolicMean
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.RandomGeometry WP.V5.OuterAssembly WP.V5.CutEdgeReindex

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W)
  (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (j : ℕ)

/-- Uniformly along the paper's original finite-density WP sequence, the
mean number of original root-containing caps discarded by the compact
Fricke screen tends to zero along a compact Borel exhaustion. -/
theorem actual_wp_native_root_offFricke_uniform_small
    (C : QuotientClassicalGeometry) (d L : ℝ) (hL : 0 ≤ L)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (hsCap : WP.Stable 0 (j+3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j+3) hsCap) (oneWaistFace (j+2)))
    [T2Space (TotalModuli (W.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))]
    [LocallyCompactSpace (TotalModuli (W.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))] :
    let R := (W.typeData 0 (j+3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j+2))),
      Monotone σ ∧ (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ Γ, nativeOpenCapRootCount
          (fun p => ¬groupInIntrinsicFrickeScreen R _ (σ i) (waistSideGroup p))
          j d L Γ ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  dsimp only
  let R := (W.typeData 0 (j+3) hsCap).referencePeripheral
  obtain ⟨σ,hMono,hSets,hExhaust,hSmall⟩ :=
    actual_wp_offFricke_inside_root_uniform_small hc W S gs ns hs j C L hL hg lam hlam hd hsCap J
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j+3) hsCap)
  refine ⟨σ,hMono,hSets,hExhaust,?_⟩
  intro ε hε
  filter_upwards [hSmall ε hε] with i hi
  filter_upwards [hi] with m hm
  obtain ⟨hg₂,F,hRead,hMean⟩ := hm
  have hMeas := (measurable_native_open_cap_omissions R (oneWaistFace (j+2)) (σ i) b hb
    (hSets i).2 j d L 0).1
  exact (actual_wp_offFricke_count_mean_le_of_labelled_fibres hc W S (hs m) hg₂ L R (σ i)
    F hRead d hMeas).trans_lt hMean

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
