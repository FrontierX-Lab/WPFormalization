import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeNearCountMean
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickeLengthFibre
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeRetainedRadius
import Papers.WP.Proof.Critical.CutBoundaryEnvelope

/-! Uniform compact omission for the original area-rooted nearby waists. -/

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

/-- The literal nearby-waist cap count omitted by the compact Fricke
screen has uniformly vanishing mean on the original WP rooting. -/
theorem actual_wp_native_near_offFricke_uniform_small
    (d L r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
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
        (∫⁻ Γ, nativeNearbyOffFrickeCapCount R _ (σ i) j d L r Γ
          ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  dsimp only
  let R := (W.typeData 0 (j+3) hsCap).referencePeripheral
  obtain ⟨σ,hMono,hSets,hExhaust,hTight⟩ :=
    actual_fixed_cap_waist_outside_fricke_tight_for_edge_box J L hL gs ns hs hg lam hlam hd
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j+3) hsCap)
  refine ⟨σ,hMono,hSets,hExhaust,?_⟩
  intro ε hε
  let U := ENNReal.ofReal (2*L*Real.sinh r)
  have hU : U+1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  have hδ : 0 < ε/(U+1) := ENNReal.div_pos hε.ne' hU
  filter_upwards [hTight _ hδ] with i hi
  filter_upwards [hi,hg.eventually_ge_atTop 3,(tendsto_order.mp hd).1 0 hlam] with m hm hmG hmD
  have hn : 1 ≤ ns m := by
    by_contra h
    have h0 : ns m = 0 := by omega
    simp [h0] at hmD
  have hVolume := WP.Critical.cut_volumeModel_pos P (gs m) (ns m) hn (hs m)
  obtain ⟨F,hRead,hMean⟩ := actual_wp_offFricke_near_root_mean_le hc (hs m) L r W S
    (by omega : 2 ≤ j+2) hsCap J (σ i) hmG hVolume hr (hSets i).2 b hb
  have hMeas := measurable_nativeNearbyOffFrickeCapCount R (oneWaistFace (j+2)) (σ i) b hb (hSets i).2 j d L r
  refine ((actual_wp_offFricke_near_count_mean_le_of_labelled_fibres hc W S (hs m)
    (by omega) L R (σ i) F hRead d r hMeas).trans hMean).trans_lt ?_
  have hProduct := ENNReal.mul_lt_of_lt_div hm
  rw [mul_comm] at hProduct
  exact (mul_le_mul_of_nonneg_right (le_add_right (le_refl U)) zero_le).trans_lt hProduct

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
