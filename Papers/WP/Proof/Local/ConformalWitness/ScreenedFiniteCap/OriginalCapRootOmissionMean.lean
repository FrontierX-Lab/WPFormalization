import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDepthCapUniform
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeCapCompactRemoval

/-! Simultaneous removal of the two physical rooted cap filters in (X.1). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Topology Classical BigOperators ENNReal MatrixGroups UpperHalfPlane
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.ParabolicMean WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.Statements WP.V5.Local.FN WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- On the original WP area-rooted sequence the combined moduli and
unit-horocycle depth omissions have uniformly vanishing mean. -/
theorem actual_wp_native_cap_root_omissions_uniform_small
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W) (C : QuotientClassicalGeometry)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (d L : ℝ) (hL : 0 ≤ L)
    (hsCap : WP.Stable 0 (j+3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j+3) hsCap) (oneWaistFace (j+2)))
    [T2Space (TotalModuli (W.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))]
    [LocallyCompactSpace (TotalModuli (W.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))] :
    let R := (W.typeData 0 (j+3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j+2))),
      Monotone σ ∧ (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ t : ℝ in atTop, ∀ᶠ m in atTop,
        (∫⁻ Γ, nativeOpenCapRootCount (fun p =>
          ¬(groupInIntrinsicFrickeScreen R _ (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p t))
          j d L Γ ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  dsimp only
  let R := (W.typeData 0 (j+3) hsCap).referencePeripheral
  obtain ⟨σ,hMono,hSets,hExhaust,hComp⟩ := actual_wp_native_root_offFricke_uniform_small
    hc W S gs ns hs j C d L hL hg lam hlam hd hsCap J
  have hDepth := actual_wp_native_root_depth_uniform_small T MI W S gs ns hs hg lam hlam hd j d L hL
  obtain ⟨r,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j+3) hsCap)
  refine ⟨σ,hMono,hSets,hExhaust,?_⟩
  intro ε hε
  have hHalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hComp _ hHalf] with i hi
  filter_upwards [hDepth _ hHalf] with t ht
  filter_upwards [hi,ht] with m hm hmt
  have hMeas := (measurable_native_open_cap_omissions R (oneWaistFace (j+2)) (σ i) b hb
    (hSets i).2 j d L t).1
  refine (lintegral_mono (native_open_cap_root_omission_le_sum R (oneWaistFace (j+2)) (σ i) j d L t)).trans_lt ?_
  rw [lintegral_add_left hMeas,←ENNReal.add_halves ε]
  exact ENNReal.add_lt_add hm hmt

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
