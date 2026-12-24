import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OriginalWaistClasses
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic

/-! The nonseparating and positive-positive separating parts of (W.8)
satisfy the original rates on the physical cut catalogue itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology

namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AnnularBorel WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.Stage1.AnnularBound WP.V5.Stage1.CyclicModels WP.V5.Local.ParabolicMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

private theorem actualWaistClassSum_nonneg (C : MulticurveCutData n 1 → Prop)
    (R : ℝ) (q : ℝ → ℝ) (hq : ∀ L, 0 ≤ q L) (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ actualWaistClassSum A hc W0 hs C R q X := by
  unfold actualWaistClassSum
  apply Finset.sum_nonneg
  intro σ _
  split_ifs
  · exact hq _
  · exact le_rfl

private theorem actualWaistClassSum_ofReal (C : MulticurveCutData n 1 → Prop)
    (R : ℝ) (q : ℝ → ℝ) (hq : ∀ L, 0 ≤ q L) (X : G.Moduli g n (fun _ => 0)) :
    actualWaistClassSum A hc W0 hs C R (fun L => ENNReal.ofReal (q L)) X =
      ENNReal.ofReal (actualWaistClassSum A hc W0 hs C R q X) := by
  unfold actualWaistClassSum
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp only [ENNReal.ofReal_zero]
  · intro σ _
    split_ifs
    · exact hq _
    · exact le_rfl

include MI S in
private theorem measurable_actualWaistClassSum_real (C : MulticurveCutData n 1 → Prop)
    (hC : ∀ {D E : MulticurveCutData n 1}, D.Isomorphism E → (C D ↔ C E))
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (R : ℝ) (q : ℝ → ℝ) (hq : Measurable q) :
    Measurable (actualWaistClassSum A hc W0 hs C R q) := by
  let qpos (L : ℝ) := max (q L) 0
  let qneg (L : ℝ) := max (-q L) 0
  have hKnown (p : ℝ → ℝ) (hp : Measurable p) (hNonneg : ∀ L, 0 ≤ p L) :
      Measurable (actualWaistClassSum A hc W0 hs C R p) := by
    have hm := (actualWaistClassSum_nn_mean A hc T MI W0 S hs C hC h11 h20 R _
      (ENNReal.measurable_ofReal.comp hp)).1.ennreal_toReal
    have he : (fun X =>
        (actualWaistClassSum A hc W0 hs C R (ENNReal.ofReal ∘ p) X).toReal) =
        actualWaistClassSum A hc W0 hs C R p := by
      funext X
      change (actualWaistClassSum A hc W0 hs C R (fun L => ENNReal.ofReal (p L)) X).toReal = _
      rw [actualWaistClassSum_ofReal A hc W0 hs C R p hNonneg X,
        ENNReal.toReal_ofReal (actualWaistClassSum_nonneg A hc W0 hs C R p hNonneg X)]
    exact he ▸ hm
  have he : actualWaistClassSum A hc W0 hs C R q =
      fun X => actualWaistClassSum A hc W0 hs C R qpos X -
        actualWaistClassSum A hc W0 hs C R qneg X := by
    funext X
    unfold actualWaistClassSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs
    · exact (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm
    · exact (sub_self 0).symm
  rw [he]
  exact (hKnown qpos (hq.max measurable_const) (fun _ => le_max_right _ _)).sub
    (hKnown qneg (hq.neg.max measurable_const) (fun _ => le_max_right _ _))

include MI S in
theorem actual_signed_waist_integral_bound (C : MulticurveCutData n 1 → Prop)
    (hC : ∀ {D E : MulticurveCutData n 1}, D.Isomorphism E → (C D ↔ C E))
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (R : ℝ) (q : ℝ → ℝ) (hq : Measurable q)
    (B : G.Moduli g n (fun _ => 0) → ℝ) (hB : Integrable B (wpProbability G g n))
    (hB₀ : ∀ X, 0 ≤ B X)
    (hMean :
      (∫⁻ X, actualWaistClassSum A hc W0 hs C R
          (fun L => ENNReal.ofReal |q L|) X ∂wpProbability G g n) =
        ∫⁻ X, ENNReal.ofReal (B X) ∂wpProbability G g n) :
    Integrable (actualWaistClassSum A hc W0 hs C R q) (wpProbability G g n) ∧
      (∫ X, |actualWaistClassSum A hc W0 hs C R q X| ∂wpProbability G g n) ≤
        ∫ X, B X ∂wpProbability G g n := by
  let absSum := actualWaistClassSum A hc W0 hs C R (fun L => |q L|)
  let realSum := actualWaistClassSum A hc W0 hs C R q
  have hA₀ : ∀ X, 0 ≤ absSum X :=
    actualWaistClassSum_nonneg A hc W0 hs C R _ (fun L => abs_nonneg (q L))
  have hMeasA := measurable_actualWaistClassSum_real A hc T MI W0 S hs C hC h11 h20 R _ hq.abs
  have hMeasR := measurable_actualWaistClassSum_real A hc T MI W0 S hs C hC h11 h20 R _ hq
  have hNN : (∫⁻ X, ENNReal.ofReal (absSum X) ∂wpProbability G g n) =
      ∫⁻ X, ENNReal.ofReal (B X) ∂wpProbability G g n := by
    simpa only [actualWaistClassSum_ofReal A hc W0 hs C R _ (fun L => abs_nonneg (q L))]
      using hMean
  have hIA : Integrable absSum (wpProbability G g n) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hMeasA.aestronglyMeasurable
      (Filter.Eventually.of_forall hA₀)).mp
    rw [hNN]
    exact (lintegral_ofReal_ne_top_iff_integrable hB.aestronglyMeasurable
      (Filter.Eventually.of_forall hB₀)).mpr hB
  have hPoint (X : G.Moduli g n (fun _ => 0)) : |realSum X| ≤ absSum X := by
    unfold realSum absSum actualWaistClassSum
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun σ _ => by
      split_ifs <;> simp))
  have hIR : Integrable realSum (wpProbability G g n) :=
    hIA.mono' hMeasR.aestronglyMeasurable (Filter.Eventually.of_forall (fun X => by
      simpa only [Real.norm_eq_abs] using hPoint X))
  refine ⟨hIR,?_⟩
  calc
    _ ≤ ∫ X, absSum X ∂wpProbability G g n :=
      integral_mono (by simpa only [Real.norm_eq_abs] using hIR.norm) hIA hPoint
    _ = _ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hA₀) hIA.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hB₀) hB.aestronglyMeasurable,hNN]

include MI S W0 in
/-- The literal physical nonseparating and two-positive-genus annuli of
Proposition W.4 have the stated absolute (O(1)) and (O(g^{-1})) bounds. -/
theorem original_nonleading_annular_rates (R : ℝ) (hR : 0 ≤ R) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ N : ℕ, ∀ (g n : ℕ), N ≤ g →
      ∀ (hs : WP.Stable g n) (j : ℕ), 0 < j → ∀ (f : BorelWindowTest R j) (K : ℝ),
        0 ≤ K → (∀ t, |f.val t| ≤ K) →
        let q := annularWeight R j f.val
        let A₀ := actualWaistClassSum A hc W0 hs (fun D => D.components = 1) R q
        let A₁ := actualWaistClassSum A hc W0 hs
          (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R q
        Integrable A₀ (wpProbability G g n) ∧ Integrable A₁ (wpProbability G g n) ∧
          (∫ X, |A₀ X| ∂wpProbability G g n) ≤ C₀*K ∧
          (∫ X, |A₁ X| ∂wpProbability G g n) ≤ C₁*K/(g : ℝ) := by
  obtain ⟨M,hM,hRange⟩ := uniform_borel_small_order_window_fibres R
  obtain ⟨N₀,hN₀⟩ := WP.V5.Stage1.NonseparatingMean.weighted_mean_uniform_upper T MI
  obtain ⟨D,hD,N₁,hN₁⟩ := WP.V5.Stage1.PositiveSeparatingMean.weighted_mean_uniform_inverse_genus T MI
  let C₀ := M*(Real.exp R*R^2)
  let C₁ := M*(Real.exp R*(R^2/2)*D)
  refine ⟨C₀,C₁,by dsimp only [C₀]; positivity,by dsimp only [C₁]; positivity,
    max 3 (max N₀ N₁),?_⟩
  intro g n hg hs j hj f K hK hf
  dsimp only
  let q := annularWeight R j f.val
  have hB (L : ℝ) : |q L| ≤ M*K := by
    dsimp only [q]
    by_cases hL : 0 < L
    · rw [annularWeight_pos R j f.val L hL]
      by_cases hs : j ≤ 2
      · have hc : j = 1 ∨ j = 2 := by omega
        simpa only [max_eq_left hK] using (hRange j hc f.val f.property.1 K hf).2.2 ⟨L,hL⟩
      · rw [(window_fibres_vanish_above_two L hL R j (by omega) f.val).2,abs_zero]
        positivity
    · rw [annularWeight_nonpos R j f.val L (le_of_not_gt hL),abs_zero]
      positivity
  have hq : Measurable q := measurable_annularWeight R j hj f.val f.property.1 K hf
  have hg3 : 3 ≤ g := (le_max_left _ _).trans hg
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  let B₀ (X : G.Moduli g n (fun _ => 0)) :=
    WP.V5.Stage1.NonseparatingMean.curveSum T X R (fun L => |q L|)
  let B₁ (X : G.Moduli g n (fun _ => 0)) :=
    WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R (fun L => |q L|)
  have hB₀ : ∀ X, 0 ≤ B₀ X := fun X => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hB₁ : ∀ X, 0 ≤ B₁ X := fun X => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have b₀ := hN₀ g ((le_max_left _ _).trans ((le_max_right _ _).trans hg)) n R hR
    (fun L => |q L|) hq.abs (M*K) (fun L _ => by simpa only [abs_abs] using hB L)
  have b₁ := hN₁ g ((le_max_right _ _).trans ((le_max_right _ _).trans hg)) n R hR
    (fun L => |q L|) hq.abs (M*K) (fun L _ => by simpa only [abs_abs] using hB L)
  have hNN := original_annular_classes_nn_mean A hc T MI W0 S hs h11 h20 R
    (fun L => ENNReal.ofReal |q L|) (ENNReal.measurable_ofReal.comp hq.abs)
  have hn₀ : ∀ X, WP.V5.Stage1.NonseparatingMean.curveSum T X R
      (fun L => ENNReal.ofReal |q L|) = ENNReal.ofReal (B₀ X) := by
    intro X
    unfold B₀ WP.V5.Stage1.NonseparatingMean.curveSum
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)).symm
  have hn₁ : ∀ X, WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R
      (fun L => ENNReal.ofReal |q L|) = ENNReal.ofReal (B₁ X) := by
    intro X
    unfold B₁ WP.V5.Stage1.PositiveSeparatingMean.curveSum
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)).symm
  obtain ⟨ha₀, hb₀⟩ := actual_signed_waist_integral_bound A hc T MI W0 S hs
    (fun D => D.components = 1) (fun e => waistClass_nonseparating_invariant e)
    h11 h20 R q hq B₀ b₀.1 hB₀ (hNN.2.2.1.trans (lintegral_congr hn₀))
  obtain ⟨ha₁, hb₁⟩ := actual_signed_waist_integral_bound A hc T MI W0 S hs
    (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) (fun e => waistClass_positiveSeparating_invariant e)
    h11 h20 R q hq B₁ b₁.1 hB₁ (hNN.2.2.2.trans (lintegral_congr hn₁))
  refine ⟨ha₀,ha₁,hb₀.trans ?_,hb₁.trans ?_⟩
  · have hb := b₀.2
    change (∫ X, |B₀ X| ∂wpProbability G g n) ≤ _ at hb
    simp_rw [abs_of_nonneg (hB₀ _)] at hb
    exact hb.trans_eq (by dsimp only [C₀]; ring)
  · have hb := b₁.2
    change (∫ X, |B₁ X| ∂wpProbability G g n) ≤ _ at hb
    simp_rw [abs_of_nonneg (hB₁ _)] at hb
    exact hb.trans_eq (by dsimp only [C₁]; ring)

include MI S W0 in
/-- Both genuine individual nonleading waist classes have a bounded combined
unscaled first moment on the original source. -/
theorem original_nonleading_waist_count_uniform_bound
    (gs ns : ℕ → ℕ) (hStable : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      let U (X : G.Moduli (gs k) (ns k) (fun _ => 0)) :=
        actualWaistClassSum A hc W0 (hStable k) (fun D => D.components = 1) R (fun _ => (1 : ℝ)) X +
        actualWaistClassSum A hc W0 (hStable k)
          (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R (fun _ => (1 : ℝ)) X
      Integrable U (wpProbability G (gs k) (ns k)) ∧
        (∫ X, U X ∂wpProbability G (gs k) (ns k)) ≤ C := by
  obtain ⟨N₀,hN₀⟩ := WP.V5.Stage1.NonseparatingMean.weighted_mean_uniform_upper T MI
  obtain ⟨D,hD,N₁,hN₁⟩ := WP.V5.Stage1.PositiveSeparatingMean.weighted_mean_uniform_inverse_genus T MI
  let C₀ := Real.exp R*R^2
  let C₁ := Real.exp R*(R^2/2)*D
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₀+C₁,by dsimp only [C₀,C₁]; positivity,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3, hg.eventually_ge_atTop N₀,
    hg.eventually_ge_atTop N₁] with k hk h₀ h₁
  let g := gs k
  let n := ns k
  let st := hStable k
  let μ := wpProbability G g n
  let q : ℝ → ℝ := fun _ => 1
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  let B₀ := fun X : G.Moduli g n (fun _ => 0) =>
    WP.V5.Stage1.NonseparatingMean.curveSum T X R q
  let B₁ := fun X : G.Moduli g n (fun _ => 0) =>
    WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R q
  have hB₀ (X) : 0 ≤ B₀ X := Finset.sum_nonneg (fun _ _ => zero_le_one)
  have hB₁ (X) : 0 ≤ B₁ X := Finset.sum_nonneg (fun _ _ => zero_le_one)
  have hq : Measurable q := measurable_const
  have hBound (t : ℝ) : |q t| ≤ 1 := by simp [q]
  have hMe₀ := hN₀ g h₀ n R hR q hq 1 (fun t _ => hBound t)
  have hMe₁ := hN₁ g h₁ n R hR q hq 1 (fun t _ => hBound t)
  let w := fun L : ℝ => ENNReal.ofReal |q L|
  have hNN := original_annular_classes_nn_mean A hc T MI W0 S st h11 h20 R w
    (ENNReal.measurable_ofReal.comp hq.abs)
  have hNNat₀ (X) : WP.V5.Stage1.NonseparatingMean.curveSum T X R w =
      ENNReal.ofReal (B₀ X) := by
    simpa only [B₀, w, q, abs_one, WP.V5.Stage1.NonseparatingMean.curveSum] using
      (ENNReal.ofReal_sum_of_nonneg (fun (_ : H.Primitive g n X) _ => (zero_le_one : 0 ≤ (1 : ℝ)))).symm
  have hNNat₁ (X) : WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R w =
      ENNReal.ofReal (B₁ X) := by
    simpa only [B₁, w, q, abs_one, WP.V5.Stage1.PositiveSeparatingMean.curveSum] using
      (ENNReal.ofReal_sum_of_nonneg (fun (_ : H.Primitive g n X) _ => (zero_le_one : 0 ≤ (1 : ℝ)))).symm
  obtain ⟨ha₀,hb₀⟩ := actual_signed_waist_integral_bound A hc T MI W0 S st
    (fun D => D.components = 1) (fun e => waistClass_nonseparating_invariant e)
    h11 h20 R q hq B₀ hMe₀.1 hB₀ (hNN.2.2.1.trans (lintegral_congr hNNat₀))
  obtain ⟨ha₁,hb₁⟩ := actual_signed_waist_integral_bound A hc T MI W0 S st
    (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) (fun e => waistClass_positiveSeparating_invariant e)
    h11 h20 R q hq B₁ hMe₁.1 hB₁ (hNN.2.2.2.trans (lintegral_congr hNNat₁))
  have hAbs₀ : (∫ X, |B₀ X| ∂μ) ≤ C₀ := by simpa only [one_mul] using hMe₀.2
  have hAbs₁ : (∫ X, |B₁ X| ∂μ) ≤ C₁ / (g : ℝ) := by simpa only [one_mul] using hMe₁.2
  simp_rw [abs_of_nonneg (hB₀ _)] at hAbs₀
  simp_rw [abs_of_nonneg (hB₁ _)] at hAbs₁
  have hAbs₀ := hb₀.trans hAbs₀
  have hAbs₁ := hb₁.trans hAbs₁
  simp_rw [abs_of_nonneg (actualWaistClassSum_nonneg A hc W0 st _ R q (fun _ => zero_le_one) _)]
    at hAbs₀ hAbs₁
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ gs k by omega)
  have hDiv : C₁ / (g : ℝ) ≤ C₁ := by
    exact (div_le_iff₀ (zero_lt_one.trans_le hg')).mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg' hC₁)
  dsimp only
  refine ⟨ha₀.add ha₁,?_⟩
  rw [integral_add ha₀ ha₁]
  exact add_le_add hAbs₀ (hAbs₁.trans hDiv)

include MI S W0 in
/-- The actual unweighted nonleading catalogue in X.1, at an arbitrary
fixed length. Its WP expectation per physical area is eventually small.
The two original nonleading cut classes are both included. -/
theorem original_nonleading_waist_count_area_eventually_small
    (gs ns : ℕ → ℕ) (hStable : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      let U (X : G.Moduli (gs k) (ns k) (fun _ => 0)) :=
        actualWaistClassSum A hc W0 (hStable k) (fun D => D.components = 1) R (fun _ => (1 : ℝ)) X +
        actualWaistClassSum A hc W0 (hStable k)
          (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R (fun _ => (1 : ℝ)) X
      Integrable U (wpProbability G (gs k) (ns k)) ∧
        (∫ X, U X ∂wpProbability G (gs k) (ns k)) / physicalArea (gs k) (ns k) ≤ ε := by
  obtain ⟨C,_hC,hBound⟩ := original_nonleading_waist_count_uniform_bound A hc T MI W0 S
    gs ns hStable hg R hR
  have hε' : 0 < 2*Real.pi*ε := by positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (C/(2*Real.pi*ε))
  filter_upwards [hg.eventually_ge_atTop 3,hg.eventually_ge_atTop N,hBound] with k hk hNk hB
  have hg' : (3 : ℝ) ≤ (gs k : ℝ) := by exact_mod_cast hk
  have hArea : 2*Real.pi*(gs k : ℝ) ≤ physicalArea (gs k) (ns k) := by
    unfold physicalArea
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn' : (0 : ℝ) ≤ (ns k : ℝ) := Nat.cast_nonneg _
    linarith
  have hC : C ≤ physicalArea (gs k) (ns k)*ε := by
    have hkR : (N : ℝ) ≤ (gs k : ℝ) := by exact_mod_cast hNk
    have hN' := (div_le_iff₀ hε').mp (hN.trans hkR)
    exact hN'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hArea hε.le])
  dsimp only at hB ⊢
  exact ⟨hB.1,(div_le_iff₀ (physicalArea_pos (gs k) (ns k) (hStable k))).mpr
    (hB.2.trans (by simpa only [mul_comm] using hC))⟩

end WP.V5.AnnularMean
