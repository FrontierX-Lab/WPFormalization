import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.Catalog

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

lemma typeSum_ofReal_toReal (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (T : ℝ)
    (f : ℝ→ℝ) (hf : ∀t,0≤f t) :
    (typeSum H X k T (fun t => ENNReal.ofReal (f t))).toReal=typeSum H X k T f := by
  unfold typeSum
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl (fun γ _ => ENNReal.toReal_ofReal (hf _))

lemma typeSum_ofReal_ne_top (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (T : ℝ) (f : ℝ→ℝ) :
    typeSum H X k T (fun t => ENNReal.ofReal (f t))≠⊤ := by
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

lemma typeSum_sub (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (T : ℝ) (f q : ℝ→ℝ) :
    typeSum H X k T (fun t => f t-q t)=typeSum H X k T f-typeSum H X k T q :=
  Finset.sum_sub_distrib (fun γ => f (H.length γ)) (fun γ => q (H.length γ))

lemma typeSum_pos_neg (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (T : ℝ) (f : ℝ→ℝ) :
    typeSum H X k T f=typeSum H X k T (fun t => max (f t) 0)-
      typeSum H X k T (fun t => max (-f t) 0) := by
  rw [←typeSum_sub]
  apply Finset.sum_congr rfl
  intro γ _
  dsimp only
  rcases le_total 0 (f (H.length γ)) with h|h
  · rw [max_eq_left h,max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
lemma typeSum_real_measurable (hg : 1≤g) (k : ℕ) (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => typeSum H X k L f) := by
  have hm (q : ℝ→ℝ) (hq : Measurable q) (hqp : ∀t,0≤q t) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => typeSum H X k L q) := by
    have hh := (typeSum_measurable H T MI (n:=n) hg k L _ (ENNReal.measurable_ofReal.comp hq)).ennreal_toReal
    have he : (fun X : G.Moduli g n (fun _ => 0) =>
        (typeSum H X k L (ENNReal.ofReal ∘ q)).toReal)=
        fun X => typeSum H X k L q := by
      funext X
      exact typeSum_ofReal_toReal H X k L q hqp
    rw [he] at hh
    exact hh
  have hp := hm (fun t => max (f t) 0) (hf.max measurable_const) (fun _ => le_max_right _ _)
  have hn := hm (fun t => max (-f t) 0) (hf.neg.max measurable_const) (fun _ => le_max_right _ _)
  have he : (fun X : G.Moduli g n (fun _ => 0) => typeSum H X k L f)=
      fun X => typeSum H X k L (fun t => max (f t) 0)-
        typeSum H X k L (fun t => max (-f t) 0) := by
    funext X
    exact typeSum_pos_neg H X k L f
  rw [he]
  exact hp.sub hn

include T MI in
lemma typeSum_integrable (hg : 2≤g) (k : ℕ) (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => typeSum H X k L f) (wpProbability G g n) := by
  apply Integrable.mono' ((SinglePlanar.single_planar_integrable G T MI hg k L).const_mul C)
    (typeSum_real_measurable H T MI (by omega) k L f hf).aestronglyMeasurable
  apply Eventually.of_forall
  intro X
  rw [Real.norm_eq_abs,H.planarCount_eq_card]
  calc
    _ ≤ ∑γ∈H.shortPlanar X k L,|f (H.length γ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_γ∈H.shortPlanar X k L,C := by
      apply Finset.sum_le_sum
      intro γ hγ
      exact hbound _ ⟨(H.length_pos γ).le,((H.mem_shortPlanar X k L γ).mp hγ).1⟩
    _ = _ := by simp [mul_comm]

lemma typeSum_zero_of_unstable (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (hk : k<2 ∨ n<k)
    (L : ℝ) {M : Type*} [AddCommMonoid M] (f : ℝ→M) : typeSum H X k L f=0 := by
  have hc := SinglePlanar.single_planar_count_zero H X k L hk
  rw [H.planarCount_eq_card,Finset.card_eq_zero] at hc
  simp only [typeSum,hc,Finset.sum_empty]

end WP.V5.Stage1.PositivePlanar.Weighted
