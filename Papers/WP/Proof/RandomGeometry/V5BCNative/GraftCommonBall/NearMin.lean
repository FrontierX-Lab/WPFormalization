import Papers.WP.Proof.RandomGeometry.V5BCNative.StarInfiniteBarrier.Exclusion

/-! Nearly minimizing chains for the ORIGINAL fixed quotient metric.
Their visited points stay in B_3r when both ends lie in B_r. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.GraftCommonBall
open Common VertexRoot DecorationPath CommonBallChains
open WP.V5.Brownian.BC.Geometry

lemma graft_link_distance_bound (g : GraftedData) (R : GraftMetricRegularity g) (x y : GraftRawPoint g)
    (hxy : graftedLinkCost g x y≠∞) :
    dist (graftProjection g R x) (graftProjection g R y)≤(graftedLinkCost g x y).toReal :=
  PairedSideHeight.projection_dist_le_link g R x y hxy

lemma actual_graft_chain_visited_distance (g : GraftedData) (R : GraftMetricRegularity g)
    (o : GraftedSurface g R) (r : ℝ) (n : ℕ) (p : Fin (n+1) → GraftRawPoint g)
    (hc : (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ))≠∞)
    (h0 : dist o (graftProjection g R (p 0))≤r)
    (hn : dist o (graftProjection g R (p ⟨n,by omega⟩))≤r) (j : Fin (n+1)) :
    dist o (graftProjection g R (p j))≤r+(∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ)).toReal/2 := by
  have hlinks := ENNReal.sum_ne_top.mp hc
  have hh := finite_chain_visited_distance o r n (fun i => graftProjection g R (p i))
    (fun i => (graftedLinkCost g (p i.castSucc) (p i.succ)).toReal)
    (fun i => graft_link_distance_bound g R _ _ (hlinks i (Finset.mem_univ i))) h0 hn j
  rw [←ENNReal.toReal_sum hlinks] at hh
  exact hh

lemma actual_graft_near_min_chain (g : GraftedData) (R : GraftMetricRegularity g) (x y : GraftRawPoint g)
    (ε : ℝ) (hε : 0<ε) :
    ∃ n : ℕ, ∃ p : Fin (n+1) → GraftRawPoint g,
      p 0=x ∧ p ⟨n,by omega⟩=y ∧
      (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ))≠∞ ∧
      (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ)).toReal<
        dist (graftProjection g R x) (graftProjection g R y)+ε := by
  classical
  let D := dist (graftProjection g R x) (graftProjection g R y)
  have hD : graftedChainEDistance g x y=ENNReal.ofReal D := (ENNReal.ofReal_toReal (R.finite x y)).symm
  have hInf : graftedChainEDistance g x y<ENNReal.ofReal (D+ε) := by
    rw [hD]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (by linarith)
  unfold graftedChainEDistance at hInf
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp hInf
  obtain ⟨p,hp⟩ := iInf_lt_iff.mp hn
  by_cases he : p 0=x ∧ p ⟨n,by omega⟩=y
  · simp only [he] at hp
    have hfinite : (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ))≠∞ :=
      (lt_of_lt_of_le hp le_top).ne
    refine ⟨n,p,he.1,he.2,hfinite,?_⟩
    have hh := (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mpr hp
    have hpos : 0≤D+ε := by dsimp only [D];positivity
    simpa only [ENNReal.toReal_ofReal hpos] using hh
  · simp only [he] at hp
    exact False.elim (not_lt_of_ge le_top hp)

/-- ALL epsilon>0 with epsilon<2r. This is the actual fixed chain metric,
not an arbitrary path-space field or a supplied geodesic localization claim. -/
theorem actual_graft_near_min_chain_within_ball (g : GraftedData) (R : GraftMetricRegularity g)
    (o : GraftedSurface g R) (r : ℝ) (_hr : 0<r) (x y : GraftRawPoint g)
    (hx : dist o (graftProjection g R x)≤r) (hy : dist o (graftProjection g R y)≤r)
    (ε : ℝ) (hε : 0<ε) (hεr : ε<2*r) :
    ∃ n : ℕ, ∃ p : Fin (n+1) → GraftRawPoint g,
      p 0=x ∧ p ⟨n,by omega⟩=y ∧
      (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ))≠∞ ∧
      (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ)).toReal<
        dist (graftProjection g R x) (graftProjection g R y)+ε ∧
      ∀ j : Fin (n+1),dist o (graftProjection g R (p j))<3*r := by
  obtain ⟨n,p,h0,hn,hcost,hNear⟩ := actual_graft_near_min_chain g R x y ε hε
  have hend : dist (graftProjection g R x) (graftProjection g R y)≤2*r := by
    have ht := dist_triangle (graftProjection g R x) o (graftProjection g R y)
    rw [dist_comm (graftProjection g R x) o] at ht
    linarith
  refine ⟨n,p,h0,hn,hcost,hNear,?_⟩
  intro j
  have hp0 : dist o (graftProjection g R (p 0))≤r := h0 ▸ hx
  have hpn : dist o (graftProjection g R (p ⟨n,by omega⟩))≤r := hn ▸ hy
  have hh := actual_graft_chain_visited_distance g R o r n p hcost hp0 hpn j
  linarith

end WP.V5.Brownian.BC.GraftCommonBall
