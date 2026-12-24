import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.MI

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

lemma weightedSum_ofReal_toReal (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : ∀x,0≤F x) :
    (weightedSum H T X L (fun x => ENNReal.ofReal (F x))).toReal=weightedSum H T X L F := by
  unfold weightedSum selectedSum
  rw [ENNReal.toReal_sum (fun p _ => by split_ifs <;> simp)]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact ENNReal.toReal_ofReal (hF _)
  · rfl

lemma weightedSum_pos_neg (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (F : (Fin 2→ℝ)→ℝ) :
    weightedSum H T X L F=weightedSum H T X L (fun x => max (F x) 0)-
      weightedSum H T X L (fun x => max (-F x) 0) := by
  unfold weightedSum selectedSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm
  · simp only [sub_zero]

lemma weightedSum_norm_bound (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (C : ℝ)
    (hbound : ∀x,(∀i,x i∈Icc (0 : ℝ) L) → |F x|≤C) :
    |weightedSum H T X L F|≤C*(count H T X L : ℝ) := by
  unfold weightedSum selectedSum
  calc
    _ ≤ ∑p : Pair H X L,|if Remaining H T p then F (lengths H p) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑p : Pair H X L,if Remaining H T p then C else 0 := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs
      · apply hbound
        intro i
        refine ⟨(H.length_pos _).le,?_⟩
        fin_cases i
        · exact curve_length_le H p.1
        · exact curve_length_le H p.2
      · norm_num
    _ = _ := by rw [←Finset.sum_filter];simp [count,mul_comm]

variable (MI : MirzakhaniIntegration G H T)
include MI in
lemma weightedSum_real_measurable (L : ℝ) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F) := by
  have hm (q : (Fin 2→ℝ)→ℝ) (hq : Measurable q) (hqp : ∀x,0≤q x) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L q) := by
    have hh := (weightedSum_measurable H T MI (g:=g) (n:=n) L _ (ENNReal.measurable_ofReal.comp hq)).ennreal_toReal
    have he : (fun X : G.Moduli g n (fun _ => 0) => (weightedSum H T X L (ENNReal.ofReal ∘ q)).toReal)=
        fun X => weightedSum H T X L q := by funext X;exact weightedSum_ofReal_toReal H T X L q hqp
    rw [he] at hh
    exact hh
  have hp := hm (fun x => max (F x) 0) (hF.max measurable_const) (fun _ => le_max_right _ _)
  have hn := hm (fun x => max (-F x) 0) (hF.neg.max measurable_const) (fun _ => le_max_right _ _)
  have he : (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F)=
      fun X => weightedSum H T X L (fun x => max (F x) 0)-weightedSum H T X L (fun x => max (-F x) 0) := by
    funext X
    exact weightedSum_pos_neg H T X L F
  rw [he]
  exact hp.sub hn

include MI in
lemma count_integrable_and_bound (L B : ℝ) (hB : 0≤B)
    (hmean : (∫⁻X : G.Moduli g n (fun _ => 0),countWindow H T X L ∂wpProbability G g n)≤
      ENNReal.ofReal B) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => (count H T X L : ℝ)) (wpProbability G g n) ∧
      (∫X : G.Moduli g n (fun _ => 0),(count H T X L : ℝ) ∂wpProbability G g n)≤B := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) => countWindow H T X L) := countWindow_measurable H T MI L
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmean
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have he : (fun X : G.Moduli g n (fun _ => 0) => (countWindow H T X L).toReal)=
      fun X => (count H T X L : ℝ) := by funext X;rw [countWindow_eq_count,ENNReal.toReal_natCast]
  rw [he] at hi
  refine ⟨hi,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean
  have hreal := integral_toReal (μ:=wpProbability G g n) hm.aemeasurable (Eventually.of_forall fun X => by
    rw [countWindow_eq_count H T X L]
    exact ENNReal.natCast_lt_top _)
  rw [←hreal,he,ENNReal.toReal_ofReal hB] at ht
  exact ht

include MI in
/-- ACTUAL bounded Borel ordered-pair weights have O(g) absolute mean,
from the completed remaining-graph volume estimate and length-only MI.
No desired pair moment, spectral estimate or new source field is assumed. -/
theorem weighted_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F)
    (C : ℝ) (hbound : ∀x,(∀i,x i∈Icc (0 : ℝ) L) → |F x|≤C) :
    ∃M : ℝ,0<M ∧ ∀ᶠj in atTop,
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => weightedSum H T X L F)
        (wpProbability G (gs j) (ns j)) ∧
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|weightedSum H T X L F|
        ∂wpProbability G (gs j) (ns j))≤M*(gs j : ℝ) := by
  have hC : 0≤C := (abs_nonneg (F (fun _ => 0))).trans (hbound _ (fun _ => ⟨le_rfl,hL⟩))
  obtain ⟨K,hK,hcount⟩ := count_lintegral_linear_bound H T MI gs ns hg lam hlam hdensity L hL
  refine ⟨C*K+1,by positivity,?_⟩
  filter_upwards [hcount] with j hj
  obtain ⟨hci,hI⟩ := count_integrable_and_bound H T MI L (K*(gs j : ℝ)) (by positivity) hj
  have hi : Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => weightedSum H T X L F)
      (wpProbability G (gs j) (ns j)) := by
    apply Integrable.mono' (hci.const_mul C)
      (weightedSum_real_measurable H T MI L F hF).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]
      exact weightedSum_norm_bound H T X L F C hbound
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),C*(count H T X L : ℝ)
        ∂wpProbability G (gs j) (ns j) :=
      integral_mono hi.abs (hci.const_mul C) (fun X => weightedSum_norm_bound H T X L F C hbound)
    _ = C*(∫X : G.Moduli (gs j) (ns j) (fun _ => 0),(count H T X L : ℝ)
        ∂wpProbability G (gs j) (ns j)) := integral_const_mul _ _
    _ ≤ C*(K*(gs j : ℝ)) := mul_le_mul_of_nonneg_left hI hC
    _ ≤ (C*K+1)*(gs j : ℝ) := by nlinarith [show (0 : ℝ)≤(gs j : ℝ) from Nat.cast_nonneg _]

end WP.V5.Stage1.OtherDisjointPairs
