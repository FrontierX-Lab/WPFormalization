import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.PositiveMI

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

lemma weightedSum_ofReal_toReal (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF0 : ∀R,0≤F R) :
    (weightedSum H T X L (fun R => ENNReal.ofReal (F R))).toReal=weightedSum H T X L F := by
  unfold weightedSum selectedSum
  rw [ENNReal.toReal_sum (fun p _ => by split_ifs <;> simp)]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact ENNReal.toReal_ofReal (hF0 _)
  · rfl

lemma weightedSum_ofReal_ne_top (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (F : (Fin 2→ℝ)→ℝ) :
    weightedSum H T X L (fun R => ENNReal.ofReal (F R))≠∞ := by
  unfold weightedSum selectedSum
  exact ENNReal.sum_ne_top.mpr (fun p _ => by split_ifs <;> simp)

lemma weightedSum_pos_neg (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (F : (Fin 2→ℝ)→ℝ) :
    weightedSum H T X L F=weightedSum H T X L (fun R => max (F R) 0)-
      weightedSum H T X L (fun R => max (-F R) 0) := by
  unfold weightedSum selectedSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm
  · simp only [sub_zero]

lemma weightedSum_abs_le (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (F : (Fin 2→ℝ)→ℝ) :
    |weightedSum H T X L F|≤weightedSum H T X L (fun R => |F R|) := by
  unfold weightedSum selectedSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp only [abs_zero]

lemma density_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤g) (R : Fin 2→ℝ) (hR : ∀i,0≤R i) : 0≤cutDensity P g n R := by
  have hs : Stable g n := by unfold Stable;omega
  have hV : 0≤volumeModel P g n := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact ENNReal.toReal_nonneg
  rw [←capType_density P g n R]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity)
    (generalPlanarStarVolumeIntegrand_nonneg G (capCounts k) hg (capCounts_stable k) R hR))

lemma density_test_integrable (P : PsiTheory) (g n : ℕ) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    IntegrableOn (fun R => F R*cutDensity P g n R*(R 0*R 1)) (Icc (0 : Fin 2→ℝ) (fun _ => L)) := by
  have hc : Continuous (fun R : Fin 2→ℝ => cutDensity P g n R*(R 0*R 1)) :=
    (density_continuous P g n).mul (by fun_prop)
  have hi : IntegrableOn (fun R => F R*(cutDensity P g n R*(R 0*R 1)))
      (Icc (0 : Fin 2→ℝ) (fun _ => L)) := by
    apply Integrable.mono' (hc.integrableOn_Icc.norm.const_mul C) (hF.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    change ‖F R*(cutDensity P g n R*(R 0*R 1))‖≤C*‖cutDensity P g n R*(R 0*R 1)‖
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound R hR) (norm_nonneg _)
  simpa only [mul_assoc] using hi

variable (MI : MirzakhaniIntegration G H T)
include MI in
lemma weightedSum_real_measurable (hg : 1≤g) (L : ℝ) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F) := by
  have hm (q : (Fin 2→ℝ)→ℝ) (hq : Measurable q) (hqp : ∀R,0≤q R) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L q) := by
    have hh := (weightedSum_measurable H T MI (g:=g) (n:=n) hg L _ (ENNReal.measurable_ofReal.comp hq)).ennreal_toReal
    have he : (fun X : G.Moduli g n (fun _ => 0) => (weightedSum H T X L (ENNReal.ofReal ∘ q)).toReal)=
        fun X => weightedSum H T X L q := by funext X;exact weightedSum_ofReal_toReal H T X L q hqp
    rw [he] at hh
    exact hh
  have hp := hm (fun R => max (F R) 0) (hF.max measurable_const) (fun _ => le_max_right _ _)
  have hn := hm (fun R => max (-F R) 0) (hF.neg.max measurable_const) (fun _ => le_max_right _ _)
  have he : (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F)=
      fun X => weightedSum H T X L (fun R => max (F R) 0)-weightedSum H T X L (fun R => max (-F R) 0) := by
    funext X
    exact weightedSum_pos_neg H T X L F
  rw [he]
  exact hp.sub hn

include MI in
lemma weightedSum_integrable (hg : 3≤g) (hn : 1≤n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F) (wpProbability G g n) := by
  have hab : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|(|F R|)|≤C := by simpa only [abs_abs] using hbound
  have hNN := leading_lintegral_ofReal H T MI hg hn L (fun R => |F R|) hF.abs (fun _ => abs_nonneg _) C hab
  have hfinite : (∫⁻X : G.Moduli g n (fun _ => 0),weightedSum H T X L (fun R => ENNReal.ofReal |F R|) ∂wpProbability G g n)≠∞ := by
    rw [hNN]
    exact ENNReal.ofReal_ne_top
  have hi := integrable_toReal_of_lintegral_ne_top
    (weightedSum_measurable H T MI (g:=g) (n:=n) (by omega) L (fun R => ENNReal.ofReal |F R|) (ENNReal.measurable_ofReal.comp hF.abs)).aemeasurable hfinite
  have he : (fun X : G.Moduli g n (fun _ => 0) => (weightedSum H T X L (fun R => ENNReal.ofReal |F R|)).toReal)=
      fun X => weightedSum H T X L (fun R => |F R|) := by
    funext X
    exact weightedSum_ofReal_toReal H T X L _ (fun _ => abs_nonneg _)
  rw [he] at hi
  apply Integrable.mono' hi (weightedSum_real_measurable H T MI (by omega) L F hF).aestronglyMeasurable
  exact Eventually.of_forall fun X => by rw [Real.norm_eq_abs];exact weightedSum_abs_le H T X L F

include MI in
lemma weightedSum_nonnegative_mean (hg : 3≤g) (hn : 1≤n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (hF0 : ∀R,0≤F R) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    (∫X : G.Moduli g n (fun _ => 0),weightedSum H T X L F ∂wpProbability G g n)=
      ∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),F R*cutDensity P g n R*(R 0*R 1) := by
  have hNN := leading_lintegral_ofReal H T MI hg hn L F hF hF0 C hbound
  have ht := congrArg ENNReal.toReal hNN
  have hl : (∫X : G.Moduli g n (fun _ => 0),weightedSum H T X L F ∂wpProbability G g n)=
      (∫⁻X : G.Moduli g n (fun _ => 0),weightedSum H T X L (fun R => ENNReal.ofReal (F R)) ∂wpProbability G g n).toReal := by
    calc
      _ = ∫X : G.Moduli g n (fun _ => 0),(weightedSum H T X L (fun R => ENNReal.ofReal (F R))).toReal ∂wpProbability G g n := by
        apply integral_congr_ae
        exact Eventually.of_forall fun X => (weightedSum_ofReal_toReal H T X L F hF0).symm
      _ = _ := by
        simpa only [Function.comp_def] using integral_toReal (μ:=wpProbability G g n)
          (weightedSum_measurable H T MI (g:=g) (n:=n) (by omega) L (fun R => ENNReal.ofReal (F R)) (ENNReal.measurable_ofReal.comp hF)).aemeasurable
          (Eventually.of_forall fun X => lt_top_iff_ne_top.mpr (weightedSum_ofReal_ne_top H T X L F))
  have hI : 0≤(∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),F R*cutDensity P g n R*(R 0*R 1)) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    exact mul_nonneg (mul_nonneg (hF0 R) (density_nonneg P G g n (by omega) R hR.1)) (mul_nonneg (hR.1 0) (hR.1 1))
  rw [←hl,ENNReal.toReal_ofReal hI] at ht
  exact ht

include MI in
/-- Exact REAL signed bounded-Borel leading-pair mean. Actual integrability
was derived above from NN MI and finite physical polynomials, never assumed. -/
theorem weightedSum_mean (hg : 3≤g) (hn : 1≤n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    (∫X : G.Moduli g n (fun _ => 0),weightedSum H T X L F ∂wpProbability G g n)=
      ∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),F R*cutDensity P g n R*(R 0*R 1) := by
  let fp (R : Fin 2→ℝ) := max (F R) 0
  let fn (R : Fin 2→ℝ) := max (-F R) 0
  have hfp : Measurable fp := hF.max measurable_const
  have hfn : Measurable fn := hF.neg.max measurable_const
  have hfp0 : ∀R,0≤fp R := fun _ => le_max_right _ _
  have hfn0 : ∀R,0≤fn R := fun _ => le_max_right _ _
  have hfpb : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|fp R|≤C := by
    intro R hR
    rw [abs_of_nonneg (hfp0 R)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hbound R hR)
  have hfnb : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|fn R|≤C := by
    intro R hR
    rw [abs_of_nonneg (hfn0 R)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hbound R hR)
  have hip := weightedSum_integrable H T MI hg hn L fp hfp C hfpb
  have hin := weightedSum_integrable H T MI hg hn L fn hfn C hfnb
  have hpp := density_test_integrable P g n L fp hfp C hfpb
  have hpn := density_test_integrable P g n L fn hfn C hfnb
  have he : (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F)=
      fun X => weightedSum H T X L fp-weightedSum H T X L fn := by
    funext X
    exact weightedSum_pos_neg H T X L F
  rw [he,integral_sub hip hin,weightedSum_nonnegative_mean H T MI hg hn L fp hfp hfp0 C hfpb,
    weightedSum_nonnegative_mean H T MI hg hn L fn hfn hfn0 C hfnb,←integral_sub hpp hpn]
  apply integral_congr_ae
  exact Eventually.of_forall fun R => by
    dsimp only
    rw [←sub_mul,←sub_mul,show fp R-fn R=F R from WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _]

end WP.V5.Stage1.TwoPlanarCaps
