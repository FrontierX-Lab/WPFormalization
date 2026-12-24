import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawHorocycle

/-! The actual finite graft's corner heights admit a common cutoff and
give a nonexpanding height on the original finite-chain metric. -/
noncomputable section
open Set
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot RootForestEdges RootForestGeometry DecorationPath
open WP.V5.Brownian.BC.Geometry

def graftCornerHeight (g : GraftedData) (v : GraftVertex g) (i : Fin 3) (z : ℍ) : ℝ :=
  -Real.log (graftCornerInverseHeight g v i z)

def clippedCornerHeight (g : GraftedData) (B : ℝ) (v : GraftVertex g) (i : Fin 3) (z : ℍ) : ℝ :=
  max 0 (graftCornerHeight g v i z - B)

def graftClippedHeight (g : GraftedData) (B : ℝ) (v : GraftVertex g) (z : ℍ) : ℝ :=
  max (clippedCornerHeight g B v 0 z)
    (max (clippedCornerHeight g B v 1 z) (clippedCornerHeight g B v 2 z))

private theorem clipping_nonneg (g : GraftedData) (B : ℝ) (v : GraftVertex g)
    (i : Fin 3) (z : ℍ) : 0 ≤ clippedCornerHeight g B v i z := le_max_left _ _

private theorem clipping_eq_zero (g : GraftedData) (B : ℝ) (v : GraftVertex g) (i : Fin 3)
    (z : ℍ) (h : graftCornerHeight g v i z ≤ B) : clippedCornerHeight g B v i z = 0 :=
  max_eq_left (sub_nonpos.mpr h)

private theorem maxLipschitz {X : Type*} [PseudoMetricSpace X] {f h : X → ℝ}
    (hf : LipschitzWith 1 f) (hh : LipschitzWith 1 h) :
    LipschitzWith 1 (fun x => max (f x) (h x)) := by
  have hOne (x y : X) : max (f x) (h x) - max (f y) (h y) ≤ dist x y := by
    have hF := hf.dist_le_mul x y
    have hH := hh.dist_le_mul x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hF hH
    have hA := (le_abs_self (f x-f y)).trans hF
    have hB := (le_abs_self (h x-h y)).trans hH
    rw [sub_le_iff_le_add,add_comm (dist x y),←max_add_add_right]
    exact max_le_max (by linarith only [hA]) (by linarith only [hB])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  exact ⟨by linarith only [hOne y x,dist_comm x y],hOne x y⟩

/-- This local cutoff is nonexpanding in the original triangle metric. -/
theorem graftClippedHeight_lipschitz_piece (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (B : ℝ) (v : GraftVertex g) :
    LipschitzWith 1 (graftClippedHeight g B v) := by
  have h (i : Fin 3) : LipschitzWith 1 (clippedCornerHeight g B v i) := by
    have hL : LipschitzWith 1 (fun z : ℍ => graftCornerHeight g v i z - B) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h := (graftCornerLog_height_lipschitz g hP hC v i).dist_le_mul y x
      simpa only [graftCornerHeight,Real.dist_eq,sub_sub_sub_cancel_right,neg_sub_neg,dist_comm y x]
        using h
    exact hL.const_max 0
  exact maxLipschitz (h 0) (maxLipschitz (h 1) (h 2))

private theorem clippedHeight_on_side (g : GraftedData) (B : ℝ) (v : GraftVertex g)
    (j : Fin 3) (t : ℝ)
    (hOff : graftCornerHeight g v (j + 2) (sidePoint j t) ≤ B) :
    graftClippedHeight g B v (sidePoint j t) =
      max (clippedCornerHeight g B v j (sidePoint j t))
        (clippedCornerHeight g B v (j+1) (sidePoint j t)) := by
  have hZero := clipping_eq_zero g B v (j + 2) (sidePoint j t) hOff
  fin_cases j
  · change clippedCornerHeight g B v 2 (sidePoint 0 t) = 0 at hZero
    change max (clippedCornerHeight g B v 0 (sidePoint 0 t))
      (max (clippedCornerHeight g B v 1 (sidePoint 0 t))
        (clippedCornerHeight g B v 2 (sidePoint 0 t))) =
      max (clippedCornerHeight g B v 0 (sidePoint 0 t))
        (clippedCornerHeight g B v 1 (sidePoint 0 t))
    rw [hZero,max_eq_left (clipping_nonneg g B v 1 (sidePoint 0 t))]
  · change clippedCornerHeight g B v 0 (sidePoint 1 t) = 0 at hZero
    change max (clippedCornerHeight g B v 0 (sidePoint 1 t))
      (max (clippedCornerHeight g B v 1 (sidePoint 1 t))
        (clippedCornerHeight g B v 2 (sidePoint 1 t))) =
      max (clippedCornerHeight g B v 1 (sidePoint 1 t))
        (clippedCornerHeight g B v 2 (sidePoint 1 t))
    rw [hZero,max_eq_right ((clipping_nonneg g B v 1 (sidePoint 1 t)).trans (le_max_left _ _))]
  · change clippedCornerHeight g B v 1 (sidePoint 2 t) = 0 at hZero
    change max (clippedCornerHeight g B v 0 (sidePoint 2 t))
      (max (clippedCornerHeight g B v 1 (sidePoint 2 t))
        (clippedCornerHeight g B v 2 (sidePoint 2 t))) =
      max (clippedCornerHeight g B v 2 (sidePoint 2 t))
        (clippedCornerHeight g B v 0 (sidePoint 2 t))
    rw [hZero,max_eq_right (clipping_nonneg g B v 2 (sidePoint 2 t)),max_comm]

private theorem clippedHeight_eq_of_raw_glue (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (B : ℝ) (x y : GraftRawPoint g)
    (hX : ∀ (j : Fin 3) (t : ℝ), graftCornerHeight g x.1 (j + 2) (sidePoint j t) ≤ B)
    (hY : ∀ (j : Fin 3) (t : ℝ), graftCornerHeight g y.1 (j + 2) (sidePoint j t) ≤ B)
    (hG : graftedGluePair g x y ∨ graftedGluePair g y x) :
    graftClippedHeight g B x.1 x.2.val = graftClippedHeight g B y.1 y.2.val := by
  have hFold (v : GraftVertex g) (hv : graftLeaf g v) (t : ℝ)
      (hOff : ∀ (j : Fin 3) (s : ℝ), graftCornerHeight g v (j+2) (sidePoint j s) ≤ B) :
      graftClippedHeight g B v (sidePoint 1 t) = graftClippedHeight g B v (sidePoint 2 (-t)) := by
    rw [clippedHeight_on_side g B v 1 t (hOff 1 t),
      clippedHeight_on_side g B v 2 (-t) (hOff 2 (-t))]
    have h := graftFold_endpoint_inverseHeights g hP hC v hv t
    simp only [clippedCornerHeight,graftCornerHeight] at ⊢
    change max (max 0 (-Real.log (graftCornerInverseHeight g v 1 (sidePoint 1 t)) - B))
      (max 0 (-Real.log (graftCornerInverseHeight g v 2 (sidePoint 1 t)) - B)) =
      max (max 0 (-Real.log (graftCornerInverseHeight g v 2 (sidePoint 2 (-t))) - B))
        (max 0 (-Real.log (graftCornerInverseHeight g v 0 (sidePoint 2 (-t))) - B))
    rw [h.1,h.2,max_comm]
  rcases (symmetric_graft_glue_iff g x y).mp hG with h | h | h
  · obtain ⟨v,w,j,k,t,h,rfl,rfl⟩ := h
    let s := graftCentre g v j + graftCentre g w k - t
    change graftClippedHeight g B v (sidePoint j t) = graftClippedHeight g B w (sidePoint k s)
    rw [clippedHeight_on_side g B v j t (hX j t),
      clippedHeight_on_side g B w k s (hY k s)]
    have he := graftPaired_endpoint_inverseHeights g hP hC h t
    simp only [clippedCornerHeight,graftCornerHeight]
    change max _ _ = max (max 0 (-Real.log (graftCornerInverseHeight g w k (sidePoint k s)) - B)) _
    rw [he.1,he.2,max_comm]
  · obtain ⟨v,t,hv,rfl,rfl⟩ := h
    exact hFold v hv t hX
  · obtain ⟨v,t,hv,rfl,rfl⟩ := h
    exact (hFold v hv t hX).symm

private theorem edist_fin_chain_le {X : Type*} [PseudoEMetricSpace X] {n : ℕ}
    (f : Fin (n + 1) → X) :
    edist (f 0) (f (Fin.last n)) ≤ ∑ i : Fin n, edist (f i.castSucc) (f i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    exact (edist_triangle (f 0) (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))).trans
      (add_le_add (by simpa only [Fin.castSucc_zero,Fin.succ_castSucc] using h) le_rfl)

/-- One cutoff works for all chains whose actual vertices stay in the
specified finite collection. Every link retains its original graft cost. -/
theorem exists_graftClippedHeight_chain_bound_on (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (U : Set (GraftVertex g)) (hU : U.Finite) :
    ∃ B : ℝ, ∀ (n : ℕ) (p : Fin (n+1) → GraftRawPoint g),
      (∀ i, (p i).1 ∈ U) →
      edist (graftClippedHeight g B (p 0).1 (p 0).2.val)
        (graftClippedHeight g B (p (Fin.last n)).1 (p (Fin.last n)).2.val) ≤
        ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) := by
  classical
  choose m hm hLower using graftCornerInverseHeight_opposite_lower g hP hC
  let : Finite U := hU
  let M : U × Fin 3 → ℝ := fun q => -Real.log (m q.1.val q.2)
  obtain ⟨B,hB⟩ := (Set.finite_range M).bddAbove
  have hOff (v : GraftVertex g) (hv : v ∈ U) (j : Fin 3) (t : ℝ) :
      graftCornerHeight g v (j + 2) (sidePoint j t) ≤ B :=
    (neg_le_neg (Real.log_le_log (hm v j) (hLower v j t))).trans
      (hB (mem_range_self ((⟨v,hv⟩,j) : U × Fin 3)))
  let F (x : GraftRawPoint g) := graftClippedHeight g B x.1 x.2.val
  have hLink (x y : GraftRawPoint g) (hx : x.1 ∈ U) (hy : y.1 ∈ U) :
      edist (F x) (F y) ≤ graftedLinkCost g x y := by
    by_cases hg : graftedGluePair g x y ∨ graftedGluePair g y x
    · change edist (graftClippedHeight g B x.1 x.2.val)
        (graftClippedHeight g B y.1 y.2.val) ≤ _
      rw [clippedHeight_eq_of_raw_glue g hP hC B x y (hOff x.1 hx) (hOff y.1 hy) hg,edist_self]
      exact bot_le
    · rw [graftedLinkCost,ite_eq_right hg]
      by_cases he : x.1 = y.1
      · rw [ite_eq_left he]
        change edist (graftClippedHeight g B x.1 x.2.val)
          (graftClippedHeight g B y.1 y.2.val) ≤ _
        rw [←he]
        simpa only [ENNReal.coe_one,one_mul] using
          (graftClippedHeight_lipschitz_piece g hP hC B x.1).edist_le_mul x.2.val y.2.val
      · rw [ite_eq_right he]
        exact le_top
  refine ⟨B,fun n p hp => ?_⟩
  exact (edist_fin_chain_le (F ∘ p)).trans (Finset.sum_le_sum fun i _ =>
    hLink _ _ (hp i.castSucc) (hp i.succ))

/-- For a finite actual graft one common cutoff makes the physical corner
height nonexpanding on every complete original chain. -/
theorem exists_graftClippedHeight_chain_bound (g : GraftedData) [Finite (GraftVertex g)]
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p)) :
    ∃ B : ℝ, ∀ x y : GraftRawPoint g,
      edist (graftClippedHeight g B x.1 x.2.val) (graftClippedHeight g B y.1 y.2.val) ≤
        graftedChainEDistance g x y := by
  classical
  obtain ⟨B,hB⟩ := exists_graftClippedHeight_chain_bound_on g hP hC univ (Set.toFinite _)
  refine ⟨B,fun x y => ?_⟩
  unfold graftedChainEDistance
  refine le_iInf₂ fun n p => ?_
  split_ifs with hp
  · rw [←hp.1,←hp.2]
    exact hB n p (fun _ => mem_univ _)
  · exact le_top

end WP.V5.Brownian.BC.GraftDeterministic
