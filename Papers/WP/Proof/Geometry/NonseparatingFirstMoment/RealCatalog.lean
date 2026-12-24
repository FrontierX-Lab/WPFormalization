import Papers.WP.Proof.Geometry.NonseparatingFirstMoment.Catalog
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.SignedMean

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.NonseparatingMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

lemma curveSum_ofReal_toReal (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (f : ℝ→ℝ) (hf : ∀t,0≤f t) :
    (curveSum T X L (fun t => ENNReal.ofReal (f t))).toReal=curveSum T X L f := by
  unfold curveSum
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl (fun _ _ => ENNReal.toReal_ofReal (hf _))

lemma curveSum_pos_neg (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→ℝ) :
    curveSum T X L f=curveSum T X L (fun t => max (f t) 0)-curveSum T X L (fun t => max (-f t) 0) := by
  unfold curveSum
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm)

lemma count_toReal_eq_card (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (hL : 0≤L) :
    (primitiveNonseparatingWindowSum T X L).toReal=((shortFamily T X L).card : ℝ) := by
  rw [←curveSum_one_eq_count T X L hL]
  simp only [curveSum,Finset.sum_const,nsmul_eq_mul,mul_one,ENNReal.toReal_natCast]

lemma curveSum_norm_bound (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→ℝ)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    |curveSum T X L f|≤C*((shortFamily T X L).card : ℝ) := by
  calc
    _ ≤ ∑γ∈shortFamily T X L,|f (H.length γ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_γ∈shortFamily T X L,C := by
      apply Finset.sum_le_sum
      intro γ hγ
      exact hbound _ ⟨(H.length_pos γ).le,((mem_shortFamily T X L γ).mp hγ).1⟩
    _ = _ := by simp [mul_comm]

variable (MI : MirzakhaniIntegration G H T)

include MI in
lemma curveSum_real_measurable (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f) := by
  have hm (q : ℝ→ℝ) (hq : Measurable q) (hqp : ∀t,0≤q t) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L q) := by
    have hh := (curveSum_measurable T MI (g:=g) (n:=n) L _ (ENNReal.measurable_ofReal.comp hq)).ennreal_toReal
    have he : (fun X : G.Moduli g n (fun _ => 0) => (curveSum T X L (ENNReal.ofReal ∘ q)).toReal)=
        fun X => curveSum T X L q := by funext X;exact curveSum_ofReal_toReal T X L q hqp
    rw [he] at hh
    exact hh
  have hp := hm (fun t => max (f t) 0) (hf.max measurable_const) (fun _ => le_max_right _ _)
  have hn := hm (fun t => max (-f t) 0) (hf.neg.max measurable_const) (fun _ => le_max_right _ _)
  have he : (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f)=
      fun X => curveSum T X L (fun t => max (f t) 0)-curveSum T X L (fun t => max (-f t) 0) := by
    funext X
    exact curveSum_pos_neg T X L f
  rw [he]
  exact hp.sub hn

end WP.V5.Stage1.NonseparatingMean
