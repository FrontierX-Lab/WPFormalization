import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.TriangleConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A proved small bounded fixed-point uniqueness lemma for the literal BC
triangle kernel. The actual bounds and equations are discharged separately;
this generic implication is not an external result or model specification. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open scoped ENNReal

def angleBox:Set AnglePair:=Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi

def realKernel (F:ℝ→ℝ) (θ:ℝ) (p:AnglePair) : ℝ :=
  if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then F p.1*F p.2 else 0

def boxedOperator (F:ℝ→ℝ) (θ:ℝ) : ℝ :=∫ p:AnglePair in angleBox,realKernel F θ p

lemma angleBox_finite : (volume:Measure AnglePair) angleBox < ∞ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top

lemma angleBox_volume : (volume:Measure AnglePair).real angleBox=Real.pi^2 := by
  rw [Measure.real,Measure.volume_eq_prod,angleBox,Measure.prod_prod,Real.volume_Icc]
  simp only [sub_zero,ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma realKernel_measurable (F:ℝ→ℝ) (hF:Measurable F) (θ:ℝ) :
    Measurable (realKernel F θ) := by
  unfold realKernel
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  · exact (hF.comp measurable_fst).mul (hF.comp measurable_snd)
  · exact measurable_const

lemma realKernel_integrable_box (F:ℝ→ℝ) (hF:Measurable F) (M:ℝ)
    (hM:∀ t:ℝ,|F t| ≤ M) (θ:ℝ) : IntegrableOn (realKernel F θ) angleBox := by
  have hc:IntegrableOn (fun _:AnglePair=>M^2) angleBox:=integrableOn_const angleBox_finite.ne
  apply hc.mono' (realKernel_measurable F hF θ).aestronglyMeasurable
  filter_upwards with p
  unfold realKernel
  split_ifs
  · rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hM p.1) (hM p.2) (abs_nonneg _) ((abs_nonneg _).trans (hM p.1))
  · simp only [norm_zero]
    exact sq_nonneg M

lemma boxedOperator_lipschitz (F G:ℝ→ℝ) (hF:Measurable F) (hG:Measurable G)
    (M D:ℝ) (hM:0 ≤ M) (hD:0 ≤ D)
    (hFM:∀ t,|F t| ≤ M) (hGM:∀ t,|G t| ≤ M)
    (hFG:∀ t,|F t-G t| ≤ D) (θ:ℝ) :
    |boxedOperator F θ-boxedOperator G θ| ≤ 2*M*Real.pi^2*D := by
  unfold boxedOperator
  rw [←integral_sub (realKernel_integrable_box F hF M hFM θ)
    (realKernel_integrable_box G hG M hGM θ)]
  have hb:∀ p:AnglePair, ‖realKernel F θ p-realKernel G θ p‖ ≤ 2*M*D := by
    intro p
    unfold realKernel
    split_ifs
    · rw [Real.norm_eq_abs]
      have he:F p.1*F p.2-G p.1*G p.2=
          (F p.1-G p.1)*F p.2+G p.1*(F p.2-G p.2):=by ring
      rw [he]
      calc
        _ ≤ |(F p.1-G p.1)*F p.2| + |G p.1*(F p.2-G p.2)| :=abs_add_le _ _
        _ = |F p.1-G p.1| * |F p.2| + |G p.1| * |F p.2-G p.2| :=by rw [abs_mul,abs_mul]
        _ ≤ D*M+M*D :=add_le_add
          (mul_le_mul (hFG p.1) (hFM p.2) (abs_nonneg _) hD)
          (mul_le_mul (hGM p.1) (hFG p.2) (abs_nonneg _) hM)
        _ = _ :=by ring
    · simp only [sub_self,norm_zero]
      positivity
  have hh:=norm_setIntegral_le_of_norm_le_const angleBox_finite (fun p _=>hb p)
  rw [Real.norm_eq_abs,angleBox_volume] at hh
  nlinarith

lemma realKernel_zero_off_box (F:ℝ→ℝ)
    (hFzero:∀ t,t∉Ico (0:ℝ) Real.pi→F t=0) (θ:ℝ) (p:AnglePair)
    (hp:p∉angleBox) : realKernel F θ p=0 := by
  classical
  have hn:¬ (p.1 ∈ Icc (0:ℝ) Real.pi ∧ p.2 ∈ Icc (0:ℝ) Real.pi):=hp
  unfold realKernel
  split_ifs
  · rcases not_and_or.mp hn with hA|hB
    · rw [hFzero p.1 (fun h=>hA ⟨h.1,h.2.le⟩),zero_mul]
    · rw [hFzero p.2 (fun h=>hB ⟨h.1,h.2.le⟩),mul_zero]
  · rfl

lemma boxedOperator_eq_full (F:ℝ→ℝ)
    (hFzero:∀ t,t∉Ico (0:ℝ) Real.pi→F t=0) (θ:ℝ) :
    boxedOperator F θ=∫ p:AnglePair,realKernel F θ p :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (realKernel_zero_off_box F hFzero θ)

lemma actual_small_triangle_fixedpoint_unique (F G:ℝ→ℝ) (x M:ℝ)
    (hF:Measurable F) (hG:Measurable G) (hM:0 ≤ M)
    (hFM:∀ t,|F t| ≤ M) (hGM:∀ t,|G t| ≤ M)
    (hSmall:2*M*Real.pi^2<1)
    (hFzero:∀ t,t∉Ico (0:ℝ) Real.pi→F t=0)
    (hGzero:∀ t,t∉Ico (0:ℝ) Real.pi→G t=0)
    (hFEq:∀ t ∈ Ico (0:ℝ) Real.pi,F t=x+boxedOperator F t)
    (hGEq:∀ t ∈ Ico (0:ℝ) Real.pi,G t=x+boxedOperator G t) : F=G := by
  let D:ℝ:=sSup (range (fun t:ℝ=>|F t-G t|))
  have hdb:BddAbove (range (fun t:ℝ=>|F t-G t|)):=by
    refine ⟨2*M,?_⟩
    rintro a ⟨t,rfl⟩
    have hh:|F t-G t| ≤ |F t|+|G t|:=by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (F t) 0 (G t)
    exact hh.trans (by linarith [hFM t,hGM t])
  have hD:∀ t:ℝ,|F t-G t| ≤ D:=fun t=>le_csSup hdb ⟨t,rfl⟩
  have hD0:0 ≤ D:=(abs_nonneg (F 0-G 0)).trans (hD 0)
  have hdc:D ≤ 2*M*Real.pi^2*D := by
    apply csSup_le (range_nonempty _)
    rintro a ⟨t,rfl⟩
    dsimp only
    by_cases ht:t ∈ Ico (0:ℝ) Real.pi
    · rw [hFEq t ht,hGEq t ht,show x+boxedOperator F t-(x+boxedOperator G t)=
        boxedOperator F t-boxedOperator G t by ring]
      exact boxedOperator_lipschitz F G hF hG M D hM hD0 hFM hGM hD t
    · rw [hFzero t ht,hGzero t ht,sub_self,abs_zero]
      positivity
  have hz:D ≤ 0:=by nlinarith
  funext t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hD t).trans hz))

end WP.V5.Brownian.BC.CoefficientRoot
