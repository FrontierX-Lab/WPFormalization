import Papers.WP.Proof.Critical.PantsUI.PairSplit
import Papers.WP.Proof.Critical.PantsTrimming.Count
import Papers.WP.Proof.Critical.PantsTrimming.Scalar

/-! Full actual second moments, including intersecting pants pairs. This is
not inferred from an event of high probability or from disjoint moments alone. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.PantsUI
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical WP.V5.Stage1.PantsTrimming
open scoped _root_.Topology ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
include A AC Cuts

theorem full_pants_second_moment_tendsto (MI : MirzakhaniIntegration G H T)
    (L : ℝ) (hL : 0≤L) (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    Tendsto (fun g => ∫⁻X : G.Moduli g (n g) (fun _ => 0),
      (H.pantsCount X L:ℝ≥0∞)^2 ∂wpProbability G g (n g)) atTop
      (𝓝 (ENNReal.ofReal (mass c L+(mass c L)^2))) := by
  have h1 := pantsCount_mean_tendsto T MI n c hc.le hn L hL
  change Tendsto _ atTop (𝓝 (ENNReal.ofReal (mass c L))) at h1
  have h2 := DisjointPants.all_critical_ordered_disjoint_moments T MI n c hc.le hn 2
    (fun _ : Fin 2 => Ioc 0 L) (fun _ => measurableSet_Ioc) L hL
    (fun _ _ hs => ⟨hs.1.le,hs.2⟩)
  have h2' : Tendsto (fun g => ∫⁻X : G.Moduli g (n g) (fun _ => 0),
      (DisjointPants.windowCount T X L (fun _ : Fin 2 => Ioc 0 L):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal ((mass c L)^2))) := by
    simpa only [Fin.prod_univ_two,mass,pow_two] using h2
  have hz := WP.V5.Stage1.OriginalIntersections.intersections_tendsto_zero A T AC Cuts
    WP.Geometry.Classical.bordered_geodesic_classics MI 2 L hL c hc n hn
  have hlo := h1.add h2'
  have hup := hlo.add hz
  simp only [add_zero] at hup
  rw [ENNReal.ofReal_add (mass_nonneg c L) (sq_nonneg (mass c L))]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hm := pantsCount_ennreal_measurable T MI (n:=n g) hg L
    rw [← lintegral_add_left' hm.aemeasurable]
    exact lintegral_mono (fun X => (pants_square_bounds T X L).1)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hm := pantsCount_ennreal_measurable T MI (n:=n g) hg L
    have hd := DisjointPants.windowCount_measurable T MI (n:=n g) hg (by decide : 0<2) L
      (fun _ : Fin 2 => Ioc 0 L) (fun _ => measurableSet_Ioc)
      (fun _ _ hs => ⟨hs.1.le,hs.2⟩)
    have hsum : AEMeasurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
        (H.pantsCount X L:ℝ≥0∞)+
          (DisjointPants.windowCount T X L (fun _ : Fin 2 => Ioc 0 L):ℝ≥0∞))
        (wpProbability G g (n g)) := hm.aemeasurable.add hd.aemeasurable
    rw [← lintegral_add_left' hm.aemeasurable,← lintegral_add_left' hsum]
    exact lintegral_mono (fun X => (pants_square_bounds T X L).2)

/-- One finite second-moment bound BEFORE ALL critical cusp sequences. -/
theorem full_pants_second_moment_uniform_bound (MI : MirzakhaniIntegration G H T)
    (L : ℝ) (hL : 0≤L) (c : ℝ) (hc : 0<c) :
    ∃ B : ℝ,0<B ∧ ∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀ᶠg in atTop,(∫⁻X : G.Moduli g (n g) (fun _ => 0),
        (H.pantsCount X L:ℝ≥0∞)^2 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal B := by
  let B := mass c L+(mass c L)^2+1
  have hB : 0<B := by dsimp only [B];nlinarith [mass_nonneg c L,sq_nonneg (mass c L)]
  refine ⟨B,hB,?_⟩
  intro n hn
  have h := full_pants_second_moment_tendsto A T AC Cuts MI L hL c hc n hn
  have hlt : ENNReal.ofReal (mass c L+(mass c L)^2)<ENNReal.ofReal B :=
    (ENNReal.ofReal_lt_ofReal_iff hB).mpr (by dsimp only [B];linarith)
  exact (h.eventually (gt_mem_nhds hlt)).mono (fun _ hx => hx.le)

end WP.V5.Stage1.PantsUI
