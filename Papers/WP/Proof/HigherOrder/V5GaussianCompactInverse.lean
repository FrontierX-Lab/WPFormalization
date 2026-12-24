import Papers.WP.Proof.HigherOrder.V5GaussianInverseUniqueness

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Actual local IFT inverses of one W glue to a single common inverse.
Both inverse equations are conclusions on the same compact-family domain. -/
lemma gaussian_compact_joint_inverse (a b : ℝ) (G : Set ℂ) (hG : IsOpen G)
    (hcover : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ G) (R : ℝ) (hR : 0 < R)
    (W : ℂ × ℂ → ℂ) (hW : AnalyticOnNhd ℂ W (G ×ˢ Metric.ball 0 R))
    (haxis : ∀ Y ∈ G, W (Y,0)=0 ∧ deriv (fun u : ℂ => W (Y,u)) 0=1) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ Y ∈ Icc a b, (Y:ℂ) ∈ V) ∧ V ⊆ G ∧ ∃ r : ℝ, 0 < r ∧
      ∃ U : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ U (V ×ˢ Metric.ball 0 r) ∧
        (∀ Y ∈ V, U (Y,0)=0 ∧ deriv (fun w : ℂ => U (Y,w)) 0=1) ∧
        ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          W (Y,U (Y,u))=u ∧ U (Y,W (Y,u))=u ∧ U (Y,u) ∈ Metric.ball (0:ℂ) R := by
  classical
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKG : K ⊆ G := by rintro Y ⟨t,ht,rfl⟩;exact hcover t ht
  have hc (Y : K) : ∃ s : Set ℂ, ∃ r : ℝ, ∃ U : ℂ × ℂ → ℂ,
      IsOpen s ∧ (Y:ℂ) ∈ s ∧ s ⊆ G ∧ 0 < r ∧
      AnalyticOnNhd ℂ U (s ×ˢ Metric.ball 0 r) ∧
      (∀ Z ∈ s, U (Z,0)=0) ∧
      (∀ Z ∈ s, ∀ u ∈ Metric.ball (0:ℂ) r, W (Z,U (Z,u))=u) ∧
      ∀ Z ∈ s, ∀ u ∈ Metric.ball (0:ℂ) r, U (Z,W (Z,u))=u := by
    have hYG := hKG Y.property
    obtain ⟨U,hU,_hU0,hUaxis,_hUd,hright,hleft⟩ := gaussian_joint_local_inverse W Y
      (hW (Y,0) ⟨hYG,Metric.mem_ball_self hR⟩)
      (by filter_upwards [hG.mem_nhds hYG] with Z hZ;exact (haxis Z hZ).1)
      (haxis Y hYG).2
    have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 ((Y:ℂ),0)) (𝓝 (Y:ℂ)) :=
      continuous_fst.continuousAt.tendsto
    have hp : ∀ᶠ v : ℂ × ℂ in 𝓝 ((Y:ℂ),0), AnalyticAt ℂ U v ∧ U (v.1,0)=0 ∧
        W (v.1,U v)=v.2 ∧ U (v.1,W v)=v.2 := by
      filter_upwards [hU.eventually_analyticAt,hfst.eventually hUaxis,hright,hleft]
        with v ha hz h1 h2
      exact ⟨ha,hz,h1,h2⟩
    obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hp
    let r : ℝ := ε/2
    have hr : 0 < r := half_pos hε
    have hrε : r < ε := half_lt_self hε
    let s : Set ℂ := Metric.ball (Y:ℂ) r ∩ G
    have hpoint (Z u : ℂ) (hZ : Z ∈ s) (hu : u ∈ Metric.ball (0:ℂ) r) :=
      hball (y := (Z,u)) (by rw [Prod.dist_eq];exact max_lt (hZ.1.trans hrε) (hu.trans hrε))
    refine ⟨s,r,U,Metric.isOpen_ball.inter hG,
      ⟨Metric.mem_ball_self hr,hYG⟩,inter_subset_right,hr,?_,?_,?_,?_⟩
    · intro v hv;exact (hpoint v.1 v.2 hv.1 hv.2).1
    · intro Z hZ;exact (hpoint Z 0 hZ (Metric.mem_ball_self hr)).2.1
    · intro Z hZ u hu;exact (hpoint Z u hZ hu).2.2.1
    · intro Z hZ u hu;exact (hpoint Z u hZ hu).2.2.2
  choose s r f hs hYs hsG hr hf hfaxis hright hleft using hc
  have hagree (i j : K) (v : ℂ × ℂ)
      (hv : v ∈ (s i ×ˢ Metric.ball 0 (r i)) ∩ (s j ×ˢ Metric.ball 0 (r j))) : f i v=f j v := by
    let r₀ : ℝ := min (r i) (r j)
    have hr₀ : 0 < r₀ := lt_min (hr i) (hr j)
    have hri : Metric.ball (0:ℂ) r₀ ⊆ Metric.ball 0 (r i) := Metric.ball_subset_ball (min_le_left _ _)
    have hrj : Metric.ball (0:ℂ) r₀ ⊆ Metric.ball 0 (r j) := Metric.ball_subset_ball (min_le_right _ _)
    have he := gaussian_inverse_ball_unique (fun u : ℂ => W (v.1,u))
      (fun u : ℂ => f i (v.1,u)) (fun u : ℂ => f j (v.1,u)) r₀ hr₀
      (hW (v.1,0) ⟨hsG i hv.1.1,Metric.mem_ball_self hR⟩).curry_right
      (by rw [(haxis v.1 (hsG i hv.1.1)).2];norm_num)
      (fun u hu => (hf i (v.1,u) ⟨hv.1.1,hri hu⟩).curry_right)
      (fun u hu => (hf j (v.1,u) ⟨hv.2.1,hrj hu⟩).curry_right)
      (hfaxis i v.1 hv.1.1) (hfaxis j v.1 hv.2.1)
      (fun u hu => hright i v.1 hv.1.1 u (hri hu))
      (fun u hu => hright j v.1 hv.2.1 u (hrj hu))
    exact he (by change dist v.2 0 < min (r i) (r j);exact lt_min hv.1.2 hv.2.2)
  obtain ⟨U,hU,hmatch⟩ := gaussian_analytic_variable_product_glue s r f hs hf hagree
  have hlocal (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ G ∧ AnalyticAt ℂ U v ∧ U (v.1,0)=0 ∧
      deriv (fun w : ℂ => U (v.1,w)) 0=1 ∧ W (v.1,U v)=v.2 ∧
      U (v.1,W v)=v.2 ∧ U v ∈ Metric.ball (0:ℂ) R := by
    let i : K := ⟨Y,hY⟩
    have hmem : (Y,(0:ℂ)) ∈ s i ×ˢ Metric.ball 0 (r i) := ⟨hYs i,Metric.mem_ball_self (hr i)⟩
    have hUa : AnalyticAt ℂ U (Y,0) := hU (Y,0) (mem_iUnion.mpr ⟨i,hmem⟩)
    have hU0 : U (Y,0)=0 := (hmatch i (Y,0) hmem).trans (hfaxis i Y (hYs i))
    have hW0 : W (Y,0)=0 := (haxis Y (hKG hY)).1
    have hWt : ContinuousAt (fun v : ℂ × ℂ => (v.1,W v)) (Y,0) :=
      continuous_fst.continuousAt.prodMk (hW (Y,0) ⟨hKG hY,Metric.mem_ball_self hR⟩).continuousAt
    have hWmem : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0), (v.1,W v) ∈ s i ×ˢ Metric.ball 0 (r i) :=
      hWt.eventually ((hs i).prod Metric.isOpen_ball |>.mem_nhds (by simpa only [hW0] using hmem))
    have hUball : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0), U v ∈ Metric.ball (0:ℂ) R :=
      hUa.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by rw [hU0];exact Metric.mem_ball_self hR))
    filter_upwards [((hs i).prod Metric.isOpen_ball).mem_nhds hmem,hWmem,hUball] with v hv hWv hUb
    have he := hmatch i v hv
    have haxisU : U (v.1,0)=0 :=
      (hmatch i (v.1,0) ⟨hv.1,Metric.mem_ball_self (hr i)⟩).trans (hfaxis i v.1 hv.1)
    have hder : deriv (fun w : ℂ => U (v.1,w)) 0=1 := by
      have ha : AnalyticAt ℂ (fun w : ℂ => U (v.1,w)) 0 :=
        (hU (v.1,0) (mem_iUnion.mpr ⟨i,⟨hv.1,Metric.mem_ball_self (hr i)⟩⟩)).curry_right
      have heq : (fun w : ℂ => W (v.1,U (v.1,w))) =ᶠ[𝓝 0] (fun w : ℂ => w) := by
        have hb : ∀ᶠ w : ℂ in 𝓝 0, w ∈ Metric.ball (0:ℂ) (r i) := Metric.ball_mem_nhds 0 (hr i)
        filter_upwards [hb] with w hw
        rw [hmatch i (v.1,w) ⟨hv.1,hw⟩]
        exact hright i v.1 hv.1 w hw
      have hWa : AnalyticAt ℂ (fun u : ℂ => W (v.1,u)) 0 :=
        (hW (v.1,0) ⟨hsG i hv.1,Metric.mem_ball_self hR⟩).curry_right
      have hdW : HasDerivAt (fun u : ℂ => W (v.1,u)) 1 (U (v.1,0)) := by
        rw [haxisU]
        simpa only [(haxis v.1 (hsG i hv.1)).2] using hWa.differentiableAt.hasDerivAt
      have hd : HasDerivAt (fun w : ℂ => W (v.1,U (v.1,w)))
          (deriv (fun w : ℂ => U (v.1,w)) 0) 0 := by
        simpa only [Function.comp_def,one_mul] using hdW.comp (h := fun w : ℂ => U (v.1,w)) 0 ha.differentiableAt.hasDerivAt
      exact (hd.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id 0)
    refine ⟨hsG i hv.1,hU v (mem_iUnion.mpr ⟨i,hv⟩),haxisU,hder,?_,?_,hUb⟩
    · rw [he];exact hright i v.1 hv.1 v.2 hv.2
    · rw [hmatch i (v.1,W v) hWv];exact hleft i v.1 hv.1 v.2 hv.2
  obtain ⟨B,hB,hKB,ρ,hρ,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ G ∧ AnalyticAt ℂ U v ∧ U (v.1,0)=0 ∧
      deriv (fun w : ℂ => U (v.1,w)) 0=1 ∧ W (v.1,U v)=v.2 ∧
      U (v.1,W v)=v.2 ∧ U v ∈ Metric.ball (0:ℂ) R) hlocal
  obtain ⟨V,hV,hconv,hcoverV,hVB⟩ := gaussian_convex_segment_neighborhood a b B hB
    (fun Y hY => hKB ⟨Y,hY,rfl⟩)
  have hVsub (Y : ℂ) (hY : Y ∈ V) : Y ∈ G :=
    (hprop Y (hVB hY) 0 (by simpa using hρ)).1
  refine ⟨V,hV,hconv,hcoverV,hVsub,ρ,hρ,U,?_,?_,?_⟩
  · intro v hv
    exact (hprop v.1 (hVB hv.1) v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).2.1
  · intro Y hY
    have ht := hprop Y (hVB hY) 0 (by simpa using hρ)
    exact ⟨ht.2.2.1,ht.2.2.2.1⟩
  · intro Y hY u hu
    exact (hprop Y (hVB hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.2.2.2

end WP.HigherOrder.V5
