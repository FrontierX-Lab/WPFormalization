import Papers.WP.Proof.Local.AnnularSecondMoment.OriginalLeading
import Papers.WP.Proof.Local.AnnularSecondMoment.Moments
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Moment

/-! The signed physically rooted leading annular-annular moment in W.5. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

universe v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.RandomGeometry WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Local.ParabolicMean WP.V5.AnnularMean WP.V5.Stage1.TwoPlanarCaps

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

private theorem leading_waist_ofReal {L : ℝ} {F : (Fin 2 → ℝ) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (X : G.Moduli g n (fun _ => 0)) :
    ENNReal.ofReal (originalLeadingWaistPairSum A hc W0 hs L F X) =
      originalLeadingWaistPairSum A hc W0 hs L (fun x => ENNReal.ofReal (F x)) X := by
  unfold originalLeadingWaistPairSum
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro σ _
    split_ifs
    · exact ENNReal.ofReal_zero
    · rfl
  · intro σ _
    split_ifs
    · exact le_rfl
    · exact hF _

include MI S0 in
private theorem leading_waist_nonnegative_mean (hg : 3 ≤ g) (hn : 1 ≤ n) (L : ℝ)
    (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (C : ℝ) (hBound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    Integrable (originalLeadingWaistPairSum A hc W0 hs L F) (wpProbability G g n) ∧
      (∫ X, originalLeadingWaistPairSum A hc W0 hs L F X ∂wpProbability G g n) =
        ∫ X, weightedSum H T X L F ∂wpProbability G g n := by
  have h11 : (g,n) ≠ (1,1) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have he := (Prod.mk.inj h).1; omega
  have hLaw := original_leading_waist_pair_nn_mean A hc T MI W0 S0 hs (by omega) h11 h20 L
    (fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal
  have hNonneg (X : G.Moduli g n (fun _ => 0)) :
      0 ≤ originalLeadingWaistPairSum A hc W0 hs L F X := by
    unfold originalLeadingWaistPairSum
    exact Finset.sum_nonneg (fun σ _ => by split_ifs; exact le_rfl; exact hF0 _)
  have hLegacyNonneg (X : G.Moduli g n (fun _ => 0)) : 0 ≤ weightedSum H T X L F := by
    rw [← weightedSum_ofReal_toReal H T X L F hF0]
    exact ENNReal.toReal_nonneg
  have hLegacy (X : G.Moduli g n (fun _ => 0)) :
      ENNReal.ofReal (weightedSum H T X L F) =
        weightedSum H T X L (fun x => ENNReal.ofReal (F x)) := by
    rw [← weightedSum_ofReal_toReal H T X L F hF0,
      ENNReal.ofReal_toReal (weightedSum_ofReal_ne_top H T X L F)]
  have hm : Measurable (originalLeadingWaistPairSum A hc W0 hs L F) := by
    convert hLaw.1.ennreal_toReal using 1
    funext X
    rw [← leading_waist_ofReal A hc W0 hs hF0, ENNReal.toReal_ofReal (hNonneg X)]
  have hi := weightedSum_integrable H T MI hg hn L F hF C hBound
  have he : (∫⁻ X, ENNReal.ofReal (originalLeadingWaistPairSum A hc W0 hs L F X)
      ∂wpProbability G g n) =
    ∫⁻ X, ENNReal.ofReal (weightedSum H T X L F) ∂wpProbability G g n := by
    simp_rw [leading_waist_ofReal A hc W0 hs hF0, hLegacy, hLaw.2]
  have hFinite := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall hLegacyNonneg)).mpr hi
  have hj := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall hNonneg)).mp (fun ht => hFinite (he.symm.trans ht))
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hNonneg),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hLegacyNonneg)] at he
  refine ⟨hj, ?_⟩
  have hReal := congrArg ENNReal.toReal he
  rwa [ENNReal.toReal_ofReal (integral_nonneg hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hLegacyNonneg)] at hReal

include MI S0 in
/-- Bounded signed Borel weights on the native physical pair have the same
exact finite-genus mean as the integrated full two-cap density. -/
theorem original_leading_waist_pair_signed_mean (hg : 3 ≤ g) (hn : 1 ≤ n) (L : ℝ)
    (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (C : ℝ)
    (hBound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    Integrable (originalLeadingWaistPairSum A hc W0 hs L F) (wpProbability G g n) ∧
      (∫ X, originalLeadingWaistPairSum A hc W0 hs L F X ∂wpProbability G g n) =
        ∫ X, weightedSum H T X L F ∂wpProbability G g n := by
  let Fp := fun x => max (F x) 0
  let Fn := fun x => max (-F x) 0
  have hFp : Measurable Fp := hF.max measurable_const
  have hFn : Measurable Fn := hF.neg.max measurable_const
  have hp0 (x : Fin 2 → ℝ) : 0 ≤ Fp x := le_max_right _ _
  have hn0 (x : Fin 2 → ℝ) : 0 ≤ Fn x := le_max_right _ _
  have hpB (x : Fin 2 → ℝ) (hx : x ∈ Icc 0 (fun _ => L)) : |Fp x| ≤ C := by
    rw [abs_of_nonneg (hp0 x)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hBound x hx)
  have hnB (x : Fin 2 → ℝ) (hx : x ∈ Icc 0 (fun _ => L)) : |Fn x| ≤ C := by
    rw [abs_of_nonneg (hn0 x)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hBound x hx)
  obtain ⟨hp, hIp⟩ := leading_waist_nonnegative_mean A hc T MI W0 S0 hs hg hn L Fp hFp hp0 C hpB
  obtain ⟨hn', hIn⟩ := leading_waist_nonnegative_mean A hc T MI W0 S0 hs hg hn L Fn hFn hn0 C hnB
  have he : originalLeadingWaistPairSum A hc W0 hs L F = fun X =>
      originalLeadingWaistPairSum A hc W0 hs L Fp X - originalLeadingWaistPairSum A hc W0 hs L Fn X := by
    funext X
    unfold originalLeadingWaistPairSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs
    · rw [sub_zero]
    · exact (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm
  rw [he]
  refine ⟨hp.sub hn', ?_⟩
  rw [integral_sub hp hn', hIp, hIn]
  rw [show (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F) =
    (fun X => weightedSum H T X L Fp - weightedSum H T X L Fn) from
      funext fun X => weightedSum_pos_neg H T X L F]
  exact (integral_sub (weightedSum_integrable H T MI hg hn L Fp hFp C hpB)
    (weightedSum_integrable H T MI hg hn L Fn hFn C hnB)).symm

include MI S0 in
/-- The original leading annular-annular contribution in (W.5) has the
product of the two printed annular limits. Each input is a bounded Borel
cyclic fibre and the normalization is the area of the same WP surface. -/
theorem original_leading_annular_area_product_limit (gs ns : ℕ → ℕ)
    (hStable : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : WindowTuple R j → ℝ) (q : WindowTuple R k → ℝ)
    (hf : Measurable f) (hq : Measurable q) (C D : ℝ)
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |q x| ≤ D) :
    Tendsto (fun m => ∫ X, originalLeadingWaistPairSum A hc W0 (hStable m) R
      (fun x => annularWeight R j f (x 0) * annularWeight R k q (x 1)) X /
        ((A.model (gs m) (ns m) X).surface.area univ).toReal^2 ∂wpProbability G (gs m) (ns m)) atTop
      (𝓝 (annularLimit (G := G) lam R j f * annularLimit (G := G) lam R k q)) := by
  obtain ⟨a, ha, huf, hwa⟩ := actual_annular_weight_bounded R j hj f hf C hC
  obtain ⟨b, _, hvq, hwb⟩ := actual_annular_weight_bounded R k hk q hq D hD
  let u := annularWeight R j f
  let v := annularWeight R k q
  let w : Fin 2 → ℝ → ℝ := ![u,v]
  let c : Fin 2 → ℝ := ![a,b]
  have hw (i : Fin 2) : Measurable (w i) := by
    fin_cases i
    · exact huf
    · exact hvq
  have hb (i : Fin 2) (t : ℝ) (_ : t ∈ Icc 0 R) : |w i t| ≤ c i := by
    fin_cases i
    · exact hwa t
    · exact hwb t
  have hLim := leading_product_moment_limit H T MI gs ns hg lam hlam hd R hR w hw c hb
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hLim
  have hA := (WP.V5.FiniteMean.genus_area_scale_tendsto gs ns hStable hg lam hlam hd).pow 2
  have ht := hA.mul hLim
  have he : (1/(2*Real.pi*(2+lam)))^2 *
      ((∫ t in Icc 0 R, u t*t*WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam t) *
      (∫ t in Icc 0 R, v t*t*WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam t)) =
      annularLimit (G := G) lam R j f * annularLimit (G := G) lam R k q := by
    unfold annularLimit u v
    ring
  rw [he] at ht
  have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 3, hn.eventually_ge_atTop 1] with m hm hnm
  have hg0 : (gs m : ℝ) ≠ 0 := by exact_mod_cast (show gs m ≠ 0 by omega)
  have hmeas : Measurable (fun x : Fin 2 → ℝ => u (x 0) * v (x 1)) :=
    (huf.comp (measurable_pi_apply 0)).mul (hvq.comp (measurable_pi_apply 1))
  have hBound (x : Fin 2 → ℝ) (_ : x ∈ Icc 0 (fun _ => R)) :
      |u (x 0) * v (x 1)| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul (hwa _) (hwb _) (abs_nonneg _) ha
  simp_rw [WP.V5.FiniteMean.actual_ambient_area SB (gs m) (ns m) (hStable m), integral_div]
  rw [(original_leading_waist_pair_signed_mean A hc T MI W0 S0 (hStable m)
    hm hnm R (fun x => u (x 0) * v (x 1)) hmeas _ hBound).2]
  field_simp [hg0]

end WP.V5.Local.AnnularVariance
