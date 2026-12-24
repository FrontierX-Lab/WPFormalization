import Papers.WP.Proof.Probability.BrownianKilledHeatKernel
import Papers.WP.Proof.Probability.OriginalWienerPastFuture

/-! The killed half-line transition applied after the actual compact
Wiener past. The barrier constraint is on the same complete path. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

/-- The lower-barrier survival set on the original time interval. -/
def wienerAboveBarrier (T : ℝ≥0) (x : ℝ) : Set WienerPath :=
  {B | ∀ t : ℝ≥0, t ≤ T → 0 ≤ x+B t}

theorem measurableSet_wienerAboveBarrier (T : ℝ≥0) (x : ℝ) :
    MeasurableSet (wienerAboveBarrier T x) := by
  rw [show wienerAboveBarrier T x = ⋂ t : Iic T, {B : WienerPath | 0 ≤ x+B t.val} by
    ext B
    simp only [wienerAboveBarrier, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t,ht⟩⟩]
  exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet

/-- The endpoint measure integrates the test on precisely the same surviving paths. -/
theorem killedWienerEndpoint_lintegral (T : ℝ≥0) (x : ℝ) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ y, φ y ∂killedWienerEndpoint T x) =
      ∫⁻ B in wienerAboveBarrier T x, φ (x+B T) ∂W := by
  change (∫⁻ y, φ y ∂(W.restrict (wienerAboveBarrier T x)).map (fun B => x+B T)) = _
  exact lintegral_map hφ (measurable_const.add (ContinuousMap.measurable_eval T))

private def pastBarrier (s : ℝ≥0) (x : ℝ) : Set C(Iic s,ℝ) := {X | ∀ u, 0 ≤ x+X u}

private def pastHeight (s : ℝ≥0) (x : ℝ) (X : C(Iic s,ℝ)) : ℝ := x+X ⟨s,mem_Iic.mpr le_rfl⟩

private theorem pastHeight_future (s t : ℝ≥0) (x : ℝ) (B : WienerPath) :
    pastHeight s x (wienerPast s B) + wienerFuture s B t = x+B (s+t) := by
  change (x+B s)+(B (s+t)-B s) = _
  ring

private theorem wienerAboveBarrier_add (s t : ℝ≥0) (x : ℝ) (B : WienerPath) :
    B ∈ wienerAboveBarrier (s+t) x ↔
      wienerPast s B ∈ pastBarrier s x ∧
        wienerFuture s B ∈ wienerAboveBarrier t (pastHeight s x (wienerPast s B)) := by
  constructor
  · intro h
    refine ⟨fun u => h u.val (u.property.trans le_self_add), ?_⟩
    intro v hv
    rw [pastHeight_future]
    exact h (s+v) (by gcongr)
  · rintro ⟨h₁,h₂⟩ u hu
    by_cases hs : u ≤ s
    · exact h₁ ⟨u,hs⟩
    · have hs' : s ≤ u := le_of_not_ge hs
      have hU : u = s+(u-s) := by rw [add_comm, tsub_add_cancel_of_le hs']
      have hv : u-s ≤ t := (tsub_le_iff_right).2 (by simpa only [add_comm] using hu)
      have hP := h₂ (u-s) hv
      rwa [pastHeight_future, ← hU] at hP

/-- A test of the original compact past and the later surviving endpoint
can be integrated against the exact killed transition at the actual cut. -/
theorem killedWiener_markov_lintegral (x : ℝ) (s t : ℝ≥0)
    (φ : C(Iic s,ℝ) × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B in wienerAboveBarrier (s+t) x,
      φ (wienerPast s B, x+B (s+t)) ∂W) =
      ∫⁻ X, (pastBarrier s x).indicator
        (fun X => ∫⁻ y, φ (X,y) ∂killedWienerEndpoint t (pastHeight s x X)) X
          ∂W.map (wienerPast s) := by
  let P := wienerPast s
  let Q := wienerFuture s
  let a := pastHeight s x
  let Ω := C(Iic s,ℝ) × WienerPath
  let S : Set Ω := {p | p.1 ∈ pastBarrier s x ∧ p.2 ∈ wienerAboveBarrier t (a p.1)}
  let f (p : Ω) := φ (p.1,a p.1+p.2 t)
  let F := S.indicator f
  have hP := measurable_wienerPast s
  have hQ := measurable_wienerFuture s
  have hS : MeasurableSet S := by
    have hA : IsClosed {p : Ω | p.1 ∈ pastBarrier s x} := by
      rw [show {p : Ω | p.1 ∈ pastBarrier s x} =
          ⋂ u : Iic s, {p : Ω | 0 ≤ x+p.1 u} by ext p; simp [pastBarrier]]
      exact isClosed_iInter fun u => isClosed_le continuous_const (by dsimp [Ω]; fun_prop)
    have hB : IsClosed {p : Ω | p.2 ∈ wienerAboveBarrier t (a p.1)} := by
      rw [show {p : Ω | p.2 ∈ wienerAboveBarrier t (a p.1)} =
          ⋂ u : Iic t, {p : Ω | 0 ≤ a p.1+p.2 u.val} by
        ext p
        simp only [wienerAboveBarrier, mem_ofPred_eq, mem_iInter]
        exact ⟨fun h u => h u.val u.property, fun h u hu => h ⟨u,hu⟩⟩]
      exact isClosed_iInter fun u => isClosed_le continuous_const
        (by dsimp [Ω,a,pastHeight]; fun_prop)
    exact (hA.inter hB).measurableSet
  have hf : Measurable f := hφ.comp (measurable_fst.prodMk (by unfold a pastHeight; dsimp [Ω]; fun_prop))
  have hF : Measurable F := hf.indicator hS
  rw [← lintegral_indicator (measurableSet_wienerAboveBarrier (s+t) x)]
  calc
    _ = ∫⁻ B, F (P B,Q B) ∂W := by
      apply lintegral_congr
      intro B
      have hEq : B ∈ wienerAboveBarrier (s+t) x ↔ (P B,Q B) ∈ S :=
        wienerAboveBarrier_add s t x B
      by_cases hB : B ∈ wienerAboveBarrier (s+t) x
      · unfold F
        rw [indicator_of_mem hB, indicator_of_mem (hEq.mp hB)]
        change φ (P B,x+B (s+t)) = φ (P B,a (P B)+Q B t)
        rw [pastHeight_future]
      · unfold F
        rw [indicator_of_notMem hB, indicator_of_notMem (hEq.not.mp hB)]
    _ = ∫⁻ p, F p ∂W.map (fun B => (P B,Q B)) :=
      (lintegral_map hF (hP.prodMk hQ)).symm
    _ = ∫⁻ X, ∫⁻ B, F (X,B) ∂W ∂W.map P := by
      have hLaw : W.map (fun B => (P B,Q B)) = (W.map P).prod W := by
        rw [(indepFun_wienerPast_future s).map_prod_eq_prod_map_map hP.aemeasurable hQ.aemeasurable,
          standardWienerPathLaw_map_future]
      rw [hLaw, lintegral_prod _ hF.aemeasurable]
    _ = _ := by
      apply lintegral_congr
      intro X
      by_cases hX : X ∈ pastBarrier s x
      · have hSlice : Measurable (fun y => φ (X,y)) :=
          hφ.comp (measurable_const.prodMk measurable_id)
        rw [indicator_of_mem hX, killedWienerEndpoint_lintegral t (a X) _ hSlice,
          ← lintegral_indicator (measurableSet_wienerAboveBarrier t (a X))]
        apply lintegral_congr
        intro B
        have hEq : (X,B) ∈ S ↔ B ∈ wienerAboveBarrier t (a X) := and_iff_right hX
        by_cases hB : B ∈ wienerAboveBarrier t (a X)
        · unfold F
          rw [indicator_of_mem hB, indicator_of_mem (hEq.mpr hB)]
        · unfold F
          rw [indicator_of_notMem hB, indicator_of_notMem (hEq.not.mpr hB)]
      · rw [indicator_of_notMem hX]
        have hZero (B : WienerPath) : F (X,B) = 0 :=
          indicator_of_notMem (show (X,B) ∉ S from fun h => hX h.1) _
        simp only [hZero, lintegral_zero]

end WP.Probability.Wiener
