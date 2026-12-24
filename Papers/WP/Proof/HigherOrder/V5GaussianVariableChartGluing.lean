import Papers.WP.Proof.HigherOrder.V5GaussianFoldOverlap
import Papers.WP.Proof.Analysis.CompactAxisNeighborhood

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The chart radius may vary before compactness is applied.  Every equality
used in this construction is an equality of the ordinary analytic functions. -/
lemma gaussian_analytic_variable_product_glue {ι : Type*}
    (s : ι → Set ℂ) (r : ι → ℝ) (f : ι → ℂ × ℂ → ℂ)
    (hs : ∀ i, IsOpen (s i))
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (s i ×ˢ Metric.ball 0 (r i)))
    (hagree : ∀ i j v, v ∈ (s i ×ˢ Metric.ball 0 (r i)) ∩
      (s j ×ˢ Metric.ball 0 (r j)) → f i v=f j v) :
    ∃ F : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ F (⋃ i, s i ×ˢ Metric.ball 0 (r i)) ∧
      ∀ i v, v ∈ s i ×ˢ Metric.ball 0 (r i) → F v=f i v := by
  classical
  let O : Set (ℂ × ℂ) := ⋃ i, s i ×ˢ Metric.ball 0 (r i)
  let F : ℂ × ℂ → ℂ := fun v =>
    if h : v ∈ O then f (Classical.choose (mem_iUnion.mp h)) v else 0
  have heq (i : ι) (v : ℂ × ℂ) (hv : v ∈ s i ×ˢ Metric.ball 0 (r i)) :
      F v=f i v := by
    have hm : v ∈ O := mem_iUnion.mpr ⟨i,hv⟩
    dsimp only [F]
    rw [dite_eq_left hm]
    exact hagree _ i v ⟨Classical.choose_spec (mem_iUnion.mp hm),hv⟩
  refine ⟨F,?_,heq⟩
  intro v hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp hv
  apply (hf i v hi).congr
  filter_upwards [((hs i).prod Metric.isOpen_ball).mem_nhds hi] with w hw
  exact (heq i w hw).symm

/-- Local actual fold charts have a single common product neighborhood after
their overlaps have been proved. No estimates are input to this gluing. -/
lemma gaussian_compact_fold_charts (K G : Set ℂ) (hK : IsCompact K)
    (hG : IsOpen G) (hKG : K ⊆ G)
    (hDX : ∀ Y ∈ G, Y ≠ (y₀:ℂ) → deriv X Y ≠ 0)
    (hlocal : ∀ Y ∈ K, ∃ q : ℂ × ℂ → ℂ,
      AnalyticAt ℂ q (Y,0) ∧
      (∀ᶠ Z : ℂ in 𝓝 Y, q (Z,0)=1) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
        X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=
          X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2)) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ G ∧
      ∃ r : ℝ, 0 < r ∧ ∃ q : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r) ∧
        (∀ Y ∈ V, q (Y,0)=1) ∧
        ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
            X Y*Complex.exp (Complex.I*u*((y₀:ℂ)-Y)^2) := by
  classical
  have hc (Y : K) : ∃ s : Set ℂ, ∃ r : ℝ, ∃ q : ℂ × ℂ → ℂ,
      IsOpen s ∧ (Y:ℂ) ∈ s ∧ s ⊆ G ∧ 0 < r ∧
      AnalyticOnNhd ℂ q (s ×ˢ Metric.ball 0 r) ∧
      (∀ Z ∈ s, q (Z,0)=1) ∧
      ∀ Z ∈ s, ∀ u ∈ Metric.ball (0:ℂ) r,
        X ((y₀:ℂ)-((y₀:ℂ)-Z)*q (Z,u))=
          X Z*Complex.exp (Complex.I*u*((y₀:ℂ)-Z)^2) := by
    obtain ⟨q,hq,haxis,hfold⟩ := hlocal Y Y.property
    have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 ((Y:ℂ),0)) (𝓝 (Y:ℂ)) :=
      continuous_fst.continuousAt.tendsto
    have hp : ∀ᶠ v : ℂ × ℂ in 𝓝 ((Y:ℂ),0),
        AnalyticAt ℂ q v ∧ q (v.1,0)=1 ∧
        X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=
          X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2) := by
      filter_upwards [hq.eventually_analyticAt,hfst.eventually haxis,hfold] with v ha hz hf
      exact ⟨ha,hz,hf⟩
    obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp hp
    let r : ℝ := R/2
    have hr : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    let s : Set ℂ := Metric.ball (Y:ℂ) r ∩ G
    have hpoint (Z u : ℂ) (hZ : Z ∈ s) (hu : u ∈ Metric.ball (0:ℂ) r) :=
      hball (y := (Z,u)) (by
        rw [Prod.dist_eq]
        exact max_lt (hZ.1.trans hrR) (hu.trans hrR))
    refine ⟨s,r,q,Metric.isOpen_ball.inter hG,
      ⟨Metric.mem_ball_self hr,hKG Y.property⟩,inter_subset_right,hr,?_,?_,?_⟩
    · intro v hv
      exact (hpoint v.1 v.2 hv.1 hv.2).1
    · intro Z hZ
      exact (hpoint Z 0 hZ (Metric.mem_ball_self hr)).2.1
    · intro Z hZ u hu
      exact (hpoint Z u hZ hu).2.2
  choose s r q hs hYs hsG hr hq haxis hfold using hc
  have hagree (i j : K) (v : ℂ × ℂ)
      (hv : v ∈ (s i ×ˢ Metric.ball 0 (r i)) ∩ (s j ×ˢ Metric.ball 0 (r j))) :
      q i v=q j v := by
    let R : ℝ := min (r i) (r j)
    have hR : 0 < R := lt_min (hr i) (hr j)
    have hri : Metric.ball (0:ℂ) R ⊆ Metric.ball 0 (r i) :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hrj : Metric.ball (0:ℂ) R ⊆ Metric.ball 0 (r j) :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hi : AnalyticOnNhd ℂ (q i) (s i ×ˢ Metric.ball 0 R) :=
      (hq i).mono (prod_mono Subset.rfl hri)
    have hj : AnalyticOnNhd ℂ (q j) (s j ×ˢ Metric.ball 0 R) :=
      (hq j).mono (prod_mono Subset.rfl hrj)
    apply gaussian_fold_product_overlap (s i) (s j) R hR
      (fun Y => ((y₀:ℂ)-Y)^2) (q i) (q j) (hs i) (hs j) hi hj
      (haxis i) (haxis j) (fun Y hY => hDX Y (hsG i hY.1))
      (fun Y hY u hu => hfold i Y hY u (hri hu))
      (fun Y hY u hu => hfold j Y hY u (hrj hu))
    exact ⟨⟨hv.1.1,hv.2.1⟩,by
      change dist v.2 0 < min (r i) (r j)
      exact lt_min hv.1.2 hv.2.2⟩
  obtain ⟨F,hF,hmatch⟩ := gaussian_analytic_variable_product_glue s r q hs hq hagree
  let O : Set (ℂ × ℂ) := ⋃ i, s i ×ˢ Metric.ball 0 (r i)
  have hO : IsOpen O := isOpen_iUnion (fun i => (hs i).prod Metric.isOpen_ball)
  have hP (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ G ∧ AnalyticAt ℂ F v ∧ F (v.1,0)=1 ∧
      X ((y₀:ℂ)-((y₀:ℂ)-v.1)*F v)=
        X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2) := by
    let i : K := ⟨Y,hY⟩
    have hmem : (Y,(0:ℂ)) ∈ s i ×ˢ Metric.ball 0 (r i) :=
      ⟨hYs i,Metric.mem_ball_self (hr i)⟩
    filter_upwards [((hs i).prod Metric.isOpen_ball).mem_nhds hmem] with v hv
    have he := hmatch i v hv
    have hz := hmatch i (v.1,0) ⟨hv.1,Metric.mem_ball_self (hr i)⟩
    exact ⟨hsG i hv.1,hF v (mem_iUnion.mpr ⟨i,hv⟩),
      hz.trans (haxis i v.1 hv.1),by rw [he];exact hfold i v.1 hv.1 v.2 hv.2⟩
  obtain ⟨V,hV,hKV,R,hR,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ G ∧ AnalyticAt ℂ F v ∧ F (v.1,0)=1 ∧
      X ((y₀:ℂ)-((y₀:ℂ)-v.1)*F v)=
        X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2)) hP
  refine ⟨V,hV,hKV,?_,R,hR,F,?_,?_,?_⟩
  · intro Y hY
    exact (hprop Y hY 0 (by simpa using hR)).1
  · intro v hv
    exact (hprop v.1 hv.1 v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).2.1
  · intro Y hY
    exact (hprop Y hY 0 (by simpa using hR)).2.2.1
  · intro Y hY u hu
    exact (hprop Y hY u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.2.2

end WP.HigherOrder.V5
