import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.FiniteGraftProper
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Assembly
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.FinitePrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonBallChains.Weighted

/-! Finite support of each original rooted ball implies properness of the
chain metric. Compactness within those original triangles uses the common
clipping bound on short chains, including their intermediate points. -/
noncomputable section
open Set Metric
open scoped ENNReal UpperHalfPlane
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut HeadBlob DecorationPath
open StarPrefixCarrier StarFiniteCompletion FiniteChainCompletion GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry

private theorem exists_raw_chain_lt (g : GraftedData) (x y : GraftRawPoint g) (R : ℝ≥0∞)
    (h : graftedChainEDistance g x y < R) :
    ∃ (n : ℕ) (p : Fin (n+1) → GraftRawPoint g), p 0 = x ∧ p (Fin.last n) = y ∧
      (∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ)) < R := by
  classical
  unfold graftedChainEDistance at h
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp h
  obtain ⟨p,hp⟩ := iInf_lt_iff.mp hn
  split_ifs at hp with h
  · exact ⟨n,p,h.1,h.2,hp⟩
  · exact (not_lt_of_ge le_top hp).elim

/-- A cutoff at each bounded radius gives properness for the original
chain quotient, including any ideal ends inside the retained triangles. -/
theorem graft_proper_of_finite_ball_support (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (G : GraftMetricRegularity g)
    (hSupport : ∀ r > (0 : ℝ), ∃ U : Set (GraftVertex g), U.Finite ∧
      ∀ y : GraftRawPoint g, dist (graftedAreaRoot g G) (graftProjection g G y) < r → y.1 ∈ U) :
    ProperSpace (GraftedSurface g G) := by
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  let o : GraftRawPoint g := (.inl g.mark.1,g.mark.2.2)
  let x₀ := graftedAreaRoot g G
  have hProj : graftProjection g G o = x₀ := rfl
  have hCompact (r : ℝ) (hr : 0 ≤ r) : IsCompact (closedBall x₀ r) := by
    let R := r+1
    have hR : 0 < R := by dsimp only [R]; linarith
    obtain ⟨U,hU,hCut⟩ := hSupport R hR
    obtain ⟨B,hClipped⟩ := exists_graftClippedHeight_chain_bound_on g hP hC U hU
    let C := graftClippedHeight g B o.1 o.2.val + R
    let K := ⋃ w : U, graftPiece g G w.val '' {z : Triangle |
      graftClippedHeight g B w.val z.val ≤ C}
    let : Finite U := hU
    have hK : IsCompact K := isCompact_iUnion (fun w =>
      (isCompact_graftClippedHeight_sublevel g hP hC B C w.val).image
        (piece_lipschitz g G w.val).continuous)
    apply hK.of_isClosed_subset isClosed_closedBall
    intro y hy
    obtain ⟨q,rfl⟩ := SeparationQuotient.surjective_mk y
    change dist (graftProjection g G q) x₀ ≤ r at hy
    have hD : graftedChainEDistance g o q < ENNReal.ofReal R := by
      rw [←ENNReal.ofReal_toReal (G.finite o q)]
      apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.2
      change dist (graftProjection g G o) (graftProjection g G q) < R
      rw [hProj,dist_comm]
      exact hy.trans_lt (by dsimp only [R]; linarith)
    obtain ⟨n,p,h0,hn,hCost⟩ := exists_raw_chain_lt g o q (ENNReal.ofReal R) hD
    have hFin : (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ)) ≠ ⊤ :=
      (hCost.trans (ENNReal.ofReal_lt_top)).ne
    have hLink (i : Fin n) (j : i ∈ Finset.univ) :
        graftedLinkCost g (p i.castSucc) (p i.succ) ≠ ⊤ := ENNReal.sum_ne_top.mp hFin i j
    have hTotal : (∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ)).toReal < R := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hCost
      rwa [ENNReal.toReal_ofReal hR.le] at h
    have hVertices (i : Fin (n+1)) : (p i).1 ∈ U := by
      apply hCut
      have hh := CommonBallChains.finite_chain_split_distance_le_sum n
        (fun j => graftProjection g G (p j)) (fun j =>
          (graftedLinkCost g (p j.castSucc) (p j.succ)).toReal)
        (fun j => ENNReal.toReal_mono (hLink j (Finset.mem_univ j))
          (chainEDistance_le_link g (p j.castSucc) (p j.succ))) i
      rw [←ENNReal.toReal_sum hLink,h0,hProj] at hh
      have hTail : 0 ≤ dist (graftProjection g G (p i))
          (graftProjection g G (p ⟨n,by omega⟩)) := dist_nonneg
      linarith only [hh,hTail,hTotal]
    have hHeight := ENNReal.toReal_mono hFin (hClipped n p hVertices)
    rw [h0,hn,edist_dist,Real.dist_eq,ENNReal.toReal_ofReal (abs_nonneg _)] at hHeight
    have hq : q.1 ∈ U := hn ▸ hVertices (Fin.last n)
    have hSublevel : graftClippedHeight g B q.1 q.2.val ≤ C := by
      dsimp only [C]
      have hAux := (neg_le_abs _).trans hHeight
      linarith only [hAux,hTotal]
    exact mem_iUnion.mpr ⟨⟨q.1,hq⟩,q.2,hSublevel,rfl⟩
  constructor
  intro x r
  by_cases hr : 0 ≤ r
  · apply (hCompact (dist x₀ x+r) (add_nonneg dist_nonneg hr)).of_isClosed_subset
      isClosed_closedBall
    intro y hy
    rw [mem_closedBall,dist_comm] at hy
    rw [mem_closedBall,dist_comm]
    exact (dist_triangle x₀ x y).trans (add_le_add le_rfl hy)
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr)]
    exact isCompact_empty

/-- For the exact infinite graft, exclusion of one actual active tail at
each bounded radius suffices for the original metric, atlas and area data. -/
theorem infiniteGraft_developingRealization_of_tail_exclusion (d : InfiniteStarSeed)
    (hP : ValidCode (patchCode (infiniteGraftedData d)))
    (hC : ∀ p, ValidCode ((infiniteGraftedData d).children p))
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (hTail : ∀ r > (0 : ℝ), ∃ k : ℕ, ∀ y : GraftRawPoint (infiniteGraftedData d),
      ActiveBelow d (infiniteChildCode d.2.2.2.2)
        (spinePath (halfSpineGeometry d.2.2.2.2) k) y.1 →
      r ≤ dist (graftedAreaRoot (infiniteGraftedData d) G)
        (graftProjection (infiniteGraftedData d) G y)) :
    Nonempty (GraftDevelopingRealization (infiniteGraftedData d)) := by
  apply graftDevelopingRealization_of_proper _ G
  apply graft_proper_of_finite_ball_support _ hP hC G
  intro r hr
  obtain ⟨k,hk⟩ := hTail r hr
  refine ⟨{v | ¬ActiveBelow d (infiniteChildCode d.2.2.2.2)
      (spinePath (halfSpineGeometry d.2.2.2.2) k) v},
    infiniteStar_finite_before_spine_edge d k,?_⟩
  intro y hy hBelow
  exact hy.not_ge (hk y hBelow)

end WP.V5.Brownian.BC.GraftDeterministic
