import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.Grid

/-! OWN finite-grid squeeze: antitone functions of the ANGLE parameter
converging pointwise to a continuous function converge uniformly on a fixed
compact interval. No monotonicity in the sequence index or rate is assumed. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.CompactCoefficient

theorem antitone_pointwise_uniform_Icc (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ)
    (hab : a≤b) (hanti : ∀ n, AntitoneOn (f n) (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hpoint : ∀ x∈Icc a b, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ x∈Icc a b, |f n x-g x|<ε := by
  classical
  intro ε hε
  by_cases he : a=b
  · subst b
    have h := (Metric.tendsto_nhds.mp (hpoint a ⟨le_rfl,le_rfl⟩)) ε hε
    filter_upwards [h] with n hn
    intro x hx
    have hxa : x=a := le_antisymm hx.2 hx.1
    simpa only [hxa,Real.dist_eq] using hn
  · have hba : a<b := lt_of_le_of_ne hab he
    have hhalf : 0<ε/2 := by linarith
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
    obtain ⟨δ,hδ,hclose⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε/2) hhalf
    have hmesh : ∀ᶠ M : ℕ in atTop, (b-a)/(M:ℝ)<δ :=
      (tendsto_const_div_atTop_nhds_zero_nat (b-a)).eventually (eventually_lt_nhds hδ)
    obtain ⟨M,hM,hMd⟩ := ((eventually_ge_atTop 1).and hmesh).exists
    have hMR : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
    let d : ℝ := (b-a)/(M:ℝ)
    have hd : 0<d := div_pos (sub_pos.mpr hba) hMR
    have hdδ : d<δ := hMd
    have hspan : d*(M:ℝ)=b-a := by dsimp [d]; field_simp
    let G : Fin (M+1) → ℝ := fun k => gridPoint a d k.val
    have hG : ∀ k : Fin (M+1), G k∈Icc a b := by
      intro k
      exact gridPoint_mem_Icc a b d M k.val hd.le hspan (by omega)
    have hEv : ∀ᶠ n : ℕ in atTop, ∀ k : Fin (M+1), dist (f n (G k)) (g (G k))<ε/2 := by
      have hforall := (Filter.eventually_all_finite (Set.finite_univ : (univ : Set (Fin (M+1))).Finite)).mpr
        (fun k _ => (Metric.tendsto_nhds.mp (hpoint (G k) (hG k))) (ε/2) hhalf)
      simpa only [mem_univ,forall_const] using hforall
    filter_upwards [hEv] with n hn
    intro x hx
    obtain ⟨i,hi,hL,hU⟩ := finite_grid_bracket a b d x M (by omega) hd hspan hx
    let L : Fin (M+1) := ⟨i,by omega⟩
    let U : Fin (M+1) := ⟨i+1,by omega⟩
    have hLx : G L≤x := hL
    have hxU : x≤G U := hU
    have hgap : G U-G L=d := gridPoint_gap a d i
    have hdL : dist (G L) x<δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hLx)]
      linarith
    have hdU : dist (G U) x<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxU)]
      linarith
    have hHL := hclose (G L) (hG L) x hx hdL
    have hHU := hclose (G U) (hG U) x hx hdU
    have hnL := hn L
    have hnU := hn U
    rw [Real.dist_eq] at hHL hHU hnL hnU
    have hfL := hanti n (hG L) hx hLx
    have hfU := hanti n hx (hG U) hxU
    apply abs_lt.mpr
    constructor
    · linarith [(abs_lt.mp hHU).1,(abs_lt.mp hnU).1]
    · linarith [(abs_lt.mp hHL).2,(abs_lt.mp hnL).2]

end WP.V5.Brownian.BC.CompactCoefficient
