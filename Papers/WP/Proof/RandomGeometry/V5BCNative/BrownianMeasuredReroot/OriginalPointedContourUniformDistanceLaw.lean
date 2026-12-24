import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourPointExchange
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformFiniteRootFibres

/-! The minimum-point and two-vertex distances have the same finite law
for the original unrestricted tree with independent uniform edge marks. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open SignedPlaneTree
open scoped ENNReal

private instance spatialVertexFintype (t : BinaryTree (Fin 3)) :
    Fintype (PlaneSpatialVertex t 0) := by
  classical
  let l := (originalPlaneSpatialContour t 0).map (fun d => (d.visit.source, d.sourceLabel))
  exact Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)

private instance signedNonempty (m : ℕ) : Nonempty (SignedPlaneTree m) :=
  ⟨(uniformPlaneLabelledTree m).support_nonempty.choose, false⟩

private instance pairNonempty (m : ℕ) : Nonempty (PairSample m) := by
  let q := Classical.choice (signedNonempty m)
  exact ⟨⟨q, none, none⟩⟩

theorem uniform_map_swap {A : Type} [Fintype A] [Nonempty A] (e : Equiv.Perm A) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype A := by
  classical
  ext x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply]
  · intro i hi
    exact ite_eq_right (fun h => hi (e.eq_symm_apply.mpr h.symm))

theorem uniformSigned_fst (m : ℕ) :
    (PMF.uniformOfFintype (SignedPlaneTree m)).map Prod.fst = uniformPlaneLabelledTree m := by
  classical
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
  simp only [uniformPlaneLabelledTree, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

variable {m : ℕ} (hm : 0 < m)

include hm in
theorem pair_card (s : SignedPlaneTree m) :
    Fintype.card (s.Point × s.Point) = (m + 2) * (m + 2) := by
  have hc : Fintype.card s.Point = m + 2 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (s.vertexEquiv hm)]
    exact (s.rotation hm).euler
  rw [Fintype.card_prod, hc]

/-- The original graph vertices at a given input, including the additional point. -/
abbrev PlaneTreePoint (q : PlaneLabelledTree m) :=
  Option (PlaneSpatialVertex (originalPlaneSpatialTree q) 0)

/-- The uniform pair on this single successor graph. -/
def uniformVertexPair (q : PlaneLabelledTree m) : PMF (PlaneTreePoint q × PlaneTreePoint q) :=
  PMF.uniformOfFintype _

/-- The distance from the extra vertex to a uniformly sampled vertex. -/
def finiteMinimumDistance (q : PlaneLabelledTree m) (z : PlaneTreePoint q × PlaneTreePoint q) :
    ℕ :=
  (originalPlaneLabelledTreeContour hm q).contour.successorGraph.dist none z.2

/-- The distance of the two independent uniform vertices. -/
def finiteUniformDistance (q : PlaneLabelledTree m) (z : PlaneTreePoint q × PlaneTreePoint q) :
    ℕ :=
  (originalPlaneLabelledTreeContour hm q).contour.successorGraph.dist z.1 z.2

/-- Repointing exchanges the minimum and a sampled vertex under the
uniform finite input law, leaving the other sampled vertex in place. -/
theorem original_plane_tree_uniform_distances :
    (uniformPlaneLabelledTree m).bind
      (fun q => (uniformVertexPair q).map (finiteMinimumDistance hm q)) =
    (uniformPlaneLabelledTree m).bind
      (fun q => (uniformVertexPair q).map (finiteUniformDistance hm q)) := by
  let P := PMF.uniformOfFintype (PairSample m)
  have hEq : P.map (minimumDist hm) = P.map (markedDist hm) := by
    calc
      _ = (P.map (exchangeEquiv hm)).map (minimumDist hm) := by
        rw [show P.map (exchangeEquiv hm) = P from uniform_map_swap _]
      _ = _ := by
        rw [PMF.map_comp]
        exact congrArg (fun f => P.map f) (funext (exchange_dist hm))
  have hP : P = (PMF.uniformOfFintype (SignedPlaneTree m)).bind
      (uniformFibre (fun s : SignedPlaneTree m => s.Point × s.Point)) :=
    uniformSigma_eq_uniformFibreBind (fun s : SignedPlaneTree m => s.Point × s.Point)
      _ (pair_card hm)
  rw [hP, PMF.map_bind, PMF.map_bind] at hEq
  simp only [uniformFibre, PMF.map_comp] at hEq
  rw [← uniformSigned_fst, PMF.bind_map, PMF.bind_map]
  exact hEq

namespace SignedPlaneTree

open FiniteLabelledContour

variable (s t : SignedPlaneTree m)
  (g : RootedQuadRotation.Iso (s.rotation hm) (t.rotation hm))

/-- The original corner at traversal time zero, independent of the root bit. -/
def firstDart : Dart s.Size := (⟨0, (s.contour hm).size_pos⟩, false)

local notation "T" => contourIso hm s t g

private theorem transport_first :
    T (s.firstDart hm) = t.firstDart hm ∨ T (s.firstDart hm) = dartFlip (t.firstDart hm) := by
  have hRoot : T (s.rootDart hm) = t.rootDart hm := by
    apply (quadDartEquiv t.duration).injective
    rw [contourIso_dart]
    exact g.root_eq
  have hStart : s.firstDart hm = s.rootDart hm ∨ s.firstDart hm = dartFlip (s.rootDart hm) := by
    unfold firstDart rootDart
    cases s.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hStart with h | h
  · rw [h, hRoot]
    unfold firstDart rootDart
    cases t.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [h, contourIso_flip, hRoot]
    unfold firstDart rootDart
    cases t.2
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem zero_distance :
    ((s.graph hm).dist ((s.contour hm).dartVertex (s.firstDart hm)) none : ℤ) =
      -(s.contour hm).contour.minimum + 1 := by
  let i : s.Rank := ⟨0, (s.contour hm).size_pos⟩
  have h0 : (s.contour hm).contour.label ((s.contour hm).vertex i) = 0 :=
    planeSpatialContour_first_sourceLabel_zero (originalPlaneSpatialTree s.1)
      (s.contour hm).size_pos
  change ((s.graph hm).dist (some ((s.contour hm).vertex i)) none : ℤ) = _
  unfold graph
  rw [CyclicLabelledContour.successorGraph_dist_point, h0, zero_sub]

theorem first_dart_bound :
    let z := ((t.graph hm).dist (send hm g ((s.contour hm).dartVertex (s.firstDart hm))) none : ℤ)
    let a := -(t.contour hm).contour.minimum
    a ≤ z ∧ z ≤ a + 1 := by
  have hD : send hm g ((s.contour hm).dartVertex (s.firstDart hm)) =
      (t.contour hm).dartVertex (T (s.firstDart hm)) := by
    unfold send
    rw [← s.vertex_atDart, Equiv.symm_apply_apply, contourIso_vertex, t.vertex_atDart]
  dsimp only
  rw [hD]
  have hz := t.zero_distance hm
  rcases transport_first hm s t g with h | h
  · rw [h, hz]
    omega
  · rw [h]
    have hd := ((t.contour hm).repointedDescends_original_iff (t.firstDart hm)).mpr rfl
    change (t.graph hm).dist ((t.contour hm).dartVertex (dartFlip (t.firstDart hm))) none + 1 =
      (t.graph hm).dist ((t.contour hm).dartVertex (t.firstDart hm)) none at hd
    omega

end SignedPlaneTree

/-- The finite counterpart of the chain distance from contour time zero
to a uniform vertex of the same successor graph. -/
def finiteZeroRootDistance (q : PlaneLabelledTree m)
    (z : PlaneTreePoint q × PlaneTreePoint q) : ℤ :=
  let c := originalPlaneLabelledTreeContour hm q
  c.contour.successorGraph.dist (some (c.vertex ⟨0, c.size_pos⟩)) z.1

def finiteNegativeMinimum (q : PlaneLabelledTree m) : ℤ :=
  -(originalPlaneLabelledTreeContour hm q).contour.minimum

private theorem exchange_scalar_bound (x : PairSample m) :
    let z := finiteZeroRootDistance hm x.1.1 x.2
    let a := finiteNegativeMinimum hm (exchangeEquiv hm x).1.1
    a ≤ z ∧ z ≤ a + 1 := by
  let y := exchangeEquiv hm x
  have h : Exchanges hm x y := exchanges_exchange hm x
  obtain ⟨g, _, hv, _⟩ := h
  have hF := first_dart_bound hm x.1 y.1 g
  dsimp only at hF
  rw [← hv, send_dist] at hF
  exact hF

include hm in
private theorem unsigned_marginal {A : Type}
    (f : ∀ q : PlaneLabelledTree m, PlaneTreePoint q × PlaneTreePoint q → A) :
    (PMF.uniformOfFintype (PairSample m)).map (fun x => f x.1.1 x.2) =
      (uniformPlaneLabelledTree m).bind (fun q => (uniformVertexPair q).map (f q)) := by
  rw [uniformSigma_eq_uniformFibreBind (fun s : SignedPlaneTree m => s.Point × s.Point)
    _ (pair_card hm), PMF.map_bind, ← uniformSigned_fst, PMF.bind_map]
  simp only [uniformFibre, PMF.map_comp]
  rfl

/-- The scalar coupling has no limiting assumption. The only finite discrepancy
is the bit specifying which endpoint of the actual root edge comes first. -/
theorem original_plane_tree_root_distance_coupled :
    ∃ L : PMF (ℤ × ℤ),
      L.map Prod.fst = (uniformPlaneLabelledTree m).bind
        (fun q => (uniformVertexPair q).map (finiteZeroRootDistance hm q)) ∧
      L.map Prod.snd = (uniformPlaneLabelledTree m).map (finiteNegativeMinimum hm) ∧
      ∀ z ∈ L.support, z.2 ≤ z.1 ∧ z.1 ≤ z.2 + 1 := by
  let P := PMF.uniformOfFintype (PairSample m)
  let f : PairSample m → ℤ := fun x => finiteZeroRootDistance hm x.1.1 x.2
  let b : PairSample m → ℤ := fun x => finiteNegativeMinimum hm x.1.1
  let F : PairSample m → ℤ × ℤ := fun x => (f x, b (exchangeEquiv hm x))
  refine ⟨P.map F, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact unsigned_marginal hm (finiteZeroRootDistance hm)
  · rw [PMF.map_comp]
    change P.map (b ∘ exchangeEquiv hm) = _
    rw [← PMF.map_comp, show P.map (exchangeEquiv hm) = P from uniform_map_swap _]
    have hb := unsigned_marginal hm
      (fun q => Function.const (PlaneTreePoint q × PlaneTreePoint q) (finiteNegativeMinimum hm q))
    simp only [PMF.map_const] at hb
    exact hb
  · intro z hz
    rw [PMF.support_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact exchange_scalar_bound hm x

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
