import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShortWaistPlanarity
import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalWaistDensity

/-! The short nonplanar event of Lemma L.2 on the original physical curves. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

open Filter Set MeasureTheory
open scoped Classical BigOperators ENNReal Topology UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RawFibre
open WP.V5.AnnularMean WP.V5.Local.FiniteDensityLaw WP.V5.DenseGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n : ℕ}

/-- The bad event selects actual short simple geodesics whose own
physical cut has no planar side. The cutoff is their geometric length. -/
def originalNonplanarShortWaistEvent (hs : WP.Stable g n) (L : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ σ : Window (A.model g n X) 1 L,
    ¬PlanarWaistCut (descriptor (A.model g n X) (hc g n X)
      (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W₀ g n hs X) σ)}

private theorem not_planar_waist_iff (D : MulticurveCutData n 1)
    (hConn : D.ConnectedWithin Finset.univ) :
    ¬PlanarWaistCut D ↔ D.components = 1 ∨ (D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) := by
  constructor
  · intro hp
    rcases OneEdgeCut.components_one_or_two D hConn with h₁|h₂
    · exact Or.inl h₁
    · refine Or.inr ⟨h₂,?_⟩
      intro c
      by_contra h
      exact hp ⟨_,OneEdgeCut.genus_zero_planarSide D hConn h₂ c (by omega)⟩
  · rintro hc ⟨_,U,hSide,hGen,_⟩
    rcases hc with h₁|⟨_,h₂⟩
    · have hCard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      have hoff := Finset.card_pos.mpr hSide.2.1
      have hon := Finset.card_pos.mpr hSide.1
      simp only [Finset.card_univ,Fintype.card_fin,h₁] at hCard
      omega
    · have hSum : U.card ≤ ∑ c ∈ U, D.genus c := by
        simpa using Finset.sum_le_sum (fun c (_ : c ∈ U) => h₂ c)
      unfold MulticurveCutData.SideGenus at hGen
      omega

private theorem original_nonplanar_short_waist_event_eq (hs : WP.Stable g n) (L : ℝ) :
    originalNonplanarShortWaistEvent A hc W₀ hs L =
      {X | 1 ≤ actualWaistClassSum A hc W₀ hs (fun D => D.components = 1) L (fun _ => (1:ℝ≥0∞)) X
        + actualWaistClassSum A hc W₀ hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) L
          (fun _ => (1:ℝ≥0∞)) X} := by
  ext X
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let β := sourceCuspEquiv W₀ g n hs X
  let D (σ : Window B 1 L) := descriptor B (hc g n X) l β σ
  let F₀ (σ : Window B 1 L) : ℝ≥0∞ :=
    @ite ℝ≥0∞ ((D σ).components = 1) (Classical.propDecidable _) 1 0
  let F₁ (σ : Window B 1 L) : ℝ≥0∞ :=
    @ite ℝ≥0∞ ((D σ).components = 2 ∧ ∀ c, 1 ≤ (D σ).genus c)
      (Classical.propDecidable _) 1 0
  have hConn (σ : Window B 1 L) : (D σ).ConnectedWithin Finset.univ :=
    descriptor_connected B (hc g n X) l β σ
  change (∃ σ, ¬PlanarWaistCut (D σ)) ↔ 1 ≤ (∑ σ, F₀ σ)+(∑ σ,F₁ σ)
  constructor
  · rintro ⟨σ,hσ⟩
    rcases (not_planar_waist_iff _ (hConn σ)).1 hσ with h₀|h₁
    · have hOne : F₀ σ = 1 := by simp only [F₀,h₀,ite_true]
      have hSum := Finset.single_le_sum (f:=F₀) (fun _ _ => bot_le) (Finset.mem_univ σ)
      exact (hOne ▸ hSum).trans (le_add_of_nonneg_right bot_le)
    · have hOne : F₁ σ = 1 := by
        unfold F₁
        split_ifs
        rfl
      have hSum := Finset.single_le_sum (f:=F₁) (fun _ _ => bot_le) (Finset.mem_univ σ)
      exact (hOne ▸ hSum).trans (le_add_of_nonneg_left bot_le)
  · intro h
    by_contra hn
    have hp (σ : Window B 1 L) : PlanarWaistCut (D σ) := by
      by_contra hσ
      exact hn ⟨σ,hσ⟩
    have hzero (σ : Window B 1 L) :
        ¬((D σ).components = 1 ∨ ((D σ).components = 2 ∧ ∀ c, 1 ≤ (D σ).genus c)) := by
      exact fun hh => ((not_planar_waist_iff _ (hConn σ)).2 hh) (hp σ)
    have hz₀ : (∑ σ, F₀ σ) = 0 := Finset.sum_eq_zero fun σ _ => by
      simp only [F₀,show ¬(D σ).components = 1 from fun hh => hzero σ (Or.inl hh),ite_false]
    have hz₁ : (∑ σ, F₁ σ) = 0 := Finset.sum_eq_zero fun σ _ => by
      simp only [F₁,show ¬((D σ).components = 2 ∧ ∀ c, 1 ≤ (D σ).genus c) from
        fun hh => hzero σ (Or.inr hh),ite_false]
    rw [hz₀,hz₁,add_zero] at h
    exact (not_le_of_gt (zero_lt_one' ℝ≥0∞)) h

include T MI Slices in
/-- The original actual short nonplanar event is Borel and has the
quadratic WP probability bound uniformly in the cusp count and length. -/
theorem original_native_short_nonplanar_probability_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ g n : ℕ, N ≤ g →
      ∀ (hs : WP.Stable g n) (L : ℝ), L ∈ Icc (0:ℝ) 1 →
        MeasurableSet (originalNonplanarShortWaistEvent A hc W₀ hs L) ∧
        wpProbability G g n (originalNonplanarShortWaistEvent A hc W₀ hs L) ≤ ENNReal.ofReal (C*L^2) := by
  obtain ⟨K,hK,N₁,hSep⟩ := WP.V5.Stage1.PositiveSeparatingMean.count_lintegral_uniform_inverse_genus T MI
  obtain ⟨N₀,hNonsep⟩ := primitive_nonseparating_volume_ratio_bound P
  let C := Real.exp 1*(1+K)
  refine ⟨C,by dsimp only [C]; positivity,max 3 (max N₀ N₁),le_max_left _ _,?_⟩
  intro g n hg hs L hL
  have hg3 : 3 ≤ g := (le_max_left _ _).trans hg
  have hN₀ : N₀ ≤ g := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hN₁ : N₁ ≤ g := ((le_max_right _ _).trans (le_max_right _ _)).trans hg
  have h11 : (g,n) ≠ (1,1) := fun h => by have hh := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have hh := congrArg Prod.fst h; omega
  let μ := wpProbability G g n
  have hLaw := original_annular_classes_nn_mean A hc T MI W₀ Slices hs h11 h20
    L (fun _ => (1:ℝ≥0∞)) measurable_const
  let A₀ := actualWaistClassSum A hc W₀ hs (fun D => D.components = 1) L (fun _ => (1:ℝ≥0∞))
  let A₁ := actualWaistClassSum A hc W₀ hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c)
    L (fun _ => (1:ℝ≥0∞))
  change Measurable A₀ ∧ Measurable A₁ ∧ _ ∧ _ at hLaw
  have hE₀ : (∫⁻ X, A₀ X ∂μ) ≤ ENNReal.ofReal (Real.exp 1*L^2) := by
    rw [hLaw.2.2.1]
    simp_rw [WP.V5.Stage1.NonseparatingMean.curveSum_one_eq_count T _ L hL.1]
    obtain ⟨hVol,hRatio⟩ := hNonsep g hN₀ n
    apply (primitiveNonseparating_probability_lintegral_upper T MI hg3 L hL.1 hVol).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp L*L^2 := by
        have he := mul_le_mul_of_nonneg_left hRatio (mul_nonneg (Real.exp_pos L).le (sq_nonneg L))
        nlinarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL.2) (sq_nonneg L)
  have hE₁ : (∫⁻ X, A₁ X ∂μ) ≤ ENNReal.ofReal (Real.exp 1*L^2*K) := by
    rw [hLaw.2.2.2]
    simp_rw [WP.V5.Stage1.PositiveSeparatingMean.curveSum_one_eq_count T _ L]
    apply (hSep g hN₁ n L hL.1).trans
    apply ENNReal.ofReal_le_ofReal
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    have hK' : K/(2*(g:ℝ)) ≤ K := div_le_self hK.le (by linarith)
    calc
      _ = (Real.exp L*L^2)*(K/(2*(g:ℝ))) := by ring
      _ ≤ (Real.exp L*L^2)*K := mul_le_mul_of_nonneg_left hK' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL.2) (sq_nonneg L)) hK.le
  have hm : Measurable (fun X => A₀ X + A₁ X) := hLaw.1.add hLaw.2.1
  rw [original_nonplanar_short_waist_event_eq]
  refine ⟨measurableSet_le measurable_const hm,?_⟩
  calc
    _ ≤ ∫⁻ X, A₀ X+A₁ X ∂μ := meas_le_lintegral₀ hm.aemeasurable (fun _ h => h)
    _ = (∫⁻ X, A₀ X ∂μ) + (∫⁻ X, A₁ X ∂μ) := lintegral_add_left hLaw.1 _
    _ ≤ ENNReal.ofReal (Real.exp 1*L^2)+ENNReal.ofReal (Real.exp 1*L^2*K) := add_le_add hE₀ hE₁
    _ = _ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [C]
      ring

include T MI Slices in
/-- The planarity part of Lemma L.2 at the original shrinking cutoff of
(17.4), with the exceptional event defined on the original physical cuts. -/
theorem original_native_short_waist_planarity_high_probability
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop) (C_M : ℝ) :
    let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
    ∃ D : ℝ, 0 < D ∧
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop,
          (wpProbability G g (n g)).real (Bad g) ≤ D*(δ g)^2 ∧
          ∀ hs : WP.Stable g (n g), Bad g = originalNonplanarShortWaistEvent A hc W₀ hs (δ g) := by
  intro δ
  obtain ⟨D,hD,N,hN,hUniform⟩ := original_native_short_nonplanar_probability_bound A hc T MI W₀ Slices
  have hStable (g : ℕ) (hg : N ≤ g) : WP.Stable g (n g) := by unfold WP.Stable; omega
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if h : N ≤ g ∧ δ g ∈ Icc (0:ℝ) 1
    then originalNonplanarShortWaistEvent A hc W₀ (hStable g h.1) (δ g) else ∅
  have hq := primitive_planar_scale_tendsto_atTop n hn
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hq).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ,supercriticalCutoffs]; rw [neg_div])
  have hEv : ∀ᶠ g in atTop, N ≤ g ∧ δ g ∈ Icc (0:ℝ) 1 := by
    filter_upwards [eventually_ge_atTop N,hq.eventually_gt_atTop 0,
      hδ.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with g hg hqg hδg
    exact ⟨hg,Real.rpow_nonneg hqg.le _,hδg.le⟩
  have hMeas (g : ℕ) : MeasurableSet (Bad g) := by
    unfold Bad
    split_ifs with h
    · exact (hUniform g (n g) h.1 _ (δ g) h.2).1
    · exact MeasurableSet.empty
  have hEq (g : ℕ) (h : N ≤ g ∧ δ g ∈ Icc (0:ℝ) 1) (hs : WP.Stable g (n g)) :
      Bad g = originalNonplanarShortWaistEvent A hc W₀ hs (δ g) := by
    unfold Bad
    split_ifs
    rfl
  have hBound : ∀ᶠ g in atTop, (wpProbability G g (n g)).real (Bad g) ≤ D*(δ g)^2 := by
    filter_upwards [hEv] with g hg
    rw [hEq g hg (hStable g hg.1)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hUniform g (n g) hg.1 _ (δ g) hg.2).2).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
  have hLim := (hδ.pow 2).const_mul D
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hLim
  refine ⟨D,hD,Bad,hMeas,squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hBound hLim,?_⟩
  filter_upwards [hBound,hEv] with g hB hE
  exact ⟨hB,hEq g hE⟩

end WP.V5.Stage1.SupercriticalActualRates
