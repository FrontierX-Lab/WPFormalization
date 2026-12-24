import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningComponentMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCutTreeBasic
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarLower
import Papers.WP.Proof.Spectral.Supercritical.ComplexCutContraction.Mass

/-! The cut-tree variance bound of (Q.10), with the original physical edge weights. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.PruningComponentVariance

open Finset WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.CutTreeContraction WP.V5.Stage1.PruningAttachmentDual
open WP.V5.Stage1.PruningComponentMass WP.V5.Stage1.PruningRetainedGoodEvent
open WP.V5.Stage1.RootLeafIsolation WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedStarLower
open scoped BigOperators

private theorem real_variance_le_anchor {V : Type*} (S : Finset V)
    (m a : V → ℝ) (hm : ∀ v, 0 ≤ m v) (anchor : ℝ) :
    (∑ v ∈ S, m v * (a v - (∑ w ∈ S, m w * a w) / (∑ w ∈ S, m w)) ^ 2) ≤
      ∑ v ∈ S, m v * (a v - anchor) ^ 2 := by
  let M := ∑ v ∈ S, m v
  let A := ∑ v ∈ S, m v * a v
  have hM : 0 ≤ M := Finset.sum_nonneg (fun v _ => hm v)
  change (∑ v ∈ S, m v * (a v - A / M) ^ 2) ≤ _
  rcases hM.eq_or_lt with hmzero | hmpos
  · have hmv (v : V) (hv : v ∈ S) : m v = 0 := by
      have h := Finset.single_le_sum (f := m) (fun w (_ : w ∈ S) => hm w) hv
      change m v ≤ M at h
      exact le_antisymm (hmzero ▸ h) (hm v)
    rw [Finset.sum_eq_zero (fun v hv => by rw [hmv v hv, zero_mul]),
      Finset.sum_eq_zero (fun v hv => by rw [hmv v hv, zero_mul])]
  · let c := A / M
    have hcenter : c * M = A := div_mul_cancel₀ _ hmpos.ne'
    have hexpand (c : ℝ) : (∑ v ∈ S, m v * (a v - c) ^ 2) =
        (∑ v ∈ S, m v * a v ^ 2) - 2 * c * A + c ^ 2 * M := by
      dsimp only [A, M]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    change (∑ v ∈ S, m v * (a v - c) ^ 2) ≤ _
    rw [hexpand, hexpand, ← hcenter]
    nlinarith only [mul_nonneg hM (sq_nonneg (anchor - c))]

private theorem complex_variance_le_anchor {V H : Type*} [Fintype V]
    [DecidableEq H] (component : V → H) (m : V → ℝ) (a : V → ℂ)
    (hm : ∀ v, 0 ≤ m v) (h : H) (anchor : ℂ) :
    (∑ v ∈ univ.filter (fun v => component v = h), m v *
      ‖a v - componentAverage component m a h‖ ^ 2) ≤
    ∑ v ∈ univ.filter (fun v => component v = h), m v * ‖a v - anchor‖ ^ 2 := by
  let S := univ.filter (fun v => component v = h)
  have hre := real_variance_le_anchor S m (fun v => (a v).re) hm anchor.re
  have him := real_variance_le_anchor S m (fun v => (a v).im) hm anchor.im
  have hreMean : (componentAverage component m a h).re =
      (∑ v ∈ S, m v * (a v).re) / ∑ v ∈ S, m v := by
    simp only [componentAverage, LinearMap.coe_mk, AddHom.coe_mk, Complex.div_ofReal_re,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, S]
  have himMean : (componentAverage component m a h).im =
      (∑ v ∈ S, m v * (a v).im) / ∑ v ∈ S, m v := by
    simp only [componentAverage, LinearMap.coe_mk, AddHom.coe_mk, Complex.div_ofReal_im,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, S]
  change (∑ v ∈ S, m v * ‖a v - componentAverage component m a h‖ ^ 2) ≤
    ∑ v ∈ S, m v * ‖a v - anchor‖ ^ 2
  simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, Complex.sub_re, Complex.sub_im,
    hreMean, himMean, mul_add, Finset.sum_add_distrib] using add_le_add hre him

variable {n r : ℕ}

private theorem anchor_real_path_bound (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (V : Finset (Fin D.components)) (hconn : D.ConnectedWithin V)
    (anchor v : Fin D.components) (ha : anchor ∈ V) (hv : v ∈ V)
    (hanchor : ∀ e ∈ D.internalEdges V, anchor ∉ U e)
    (a : Fin D.components → ℝ) (depth : ℝ)
    (hdepth : ((univ.filter (fun e => v ∈ U e)).card : ℝ) ≤ depth) :
    (a v - a anchor) ^ 2 ≤ depth *
      ∑ e ∈ (D.internalEdges V).filter (fun e => v ∈ U e), edgeJump D a e ^ 2 := by
  let U' := rootAwaySides D U anchor
  have hU' (e : Fin r) : D.IsSide e (U' e) ∧ anchor ∉ U' e := by
    by_cases h : anchor ∈ U e
    · refine ⟨?_, by simp [U', rootAwaySides, h]⟩
      simpa only [U', rootAwaySides, ite_eq_left h] using
        WP.V5.Stage1.TreeSides.side_complement D e (U e) (hside e)
    · exact ⟨by simpa [U', rootAwaySides, h] using hside e, by simp [U', rootAwaySides, h]⟩
  have hlocal (e : Fin r) (he : e ∈ D.internalEdges V) : U' e = U e := by
    simp [U', rootAwaySides, hanchor e he]
  have htel := value_sub_root_eq_potential D U' V (fun e => (hU' e).1)
    hconn anchor ha (fun e => (hU' e).2) a v hv
  unfold potential at htel
  let S := (D.internalEdges V).filter (fun e => v ∈ U e)
  have hS : a v - a anchor = ∑ e ∈ S, rootedJump D U a e := by
    rw [htel]
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    have h := hlocal e he
    simp only [rootedJump, childEnd, parentEnd, h]
  have hjump (e : Fin r) : rootedJump D U a e ^ 2 = edgeJump D a e ^ 2 := by
    rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · rw [rootedJump, edgeJump, h₀, h₁]
    · rw [rootedJump, edgeJump, h₀, h₁]
      ring
  have hcard : (S.card : ℝ) ≤ depth := by
    refine le_trans ?_ hdepth
    exact_mod_cast Finset.card_le_card (show S ⊆ univ.filter (fun e => v ∈ U e) from
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
  rw [hS]
  calc
    _ ≤ (S.card : ℝ) * ∑ e ∈ S, rootedJump D U a e ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ depth * ∑ e ∈ S, edgeJump D a e ^ 2 := by
      simp only [hjump]
      exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem anchor_complex_path_bound (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (V : Finset (Fin D.components)) (hconn : D.ConnectedWithin V)
    (anchor v : Fin D.components) (ha : anchor ∈ V) (hv : v ∈ V)
    (hanchor : ∀ e ∈ D.internalEdges V, anchor ∉ U e)
    (a : Fin D.components → ℂ) (depth : ℝ)
    (hdepth : ((univ.filter (fun e => v ∈ U e)).card : ℝ) ≤ depth) :
    ‖a v - a anchor‖ ^ 2 ≤ depth * ∑ e ∈ (D.internalEdges V).filter (fun e => v ∈ U e),
      ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2 := by
  have hre := anchor_real_path_bound D U hside V hconn anchor v ha hv hanchor
    (fun w => (a w).re) depth hdepth
  have him := anchor_real_path_bound D U hside V hconn anchor v ha hv hanchor
    (fun w => (a w).im) depth hdepth
  simpa only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    ← sq, mul_add, Finset.sum_add_distrib, edgeJump] using add_le_add hre him

/-- Use the original root-away branch mass to pay for every internal edge of
a component. Each original vertex belongs to one component and is charged
at most once at each edge. -/
theorem component_variance_le_high_edges (D : MulticurveCutData n r)
    {H : Type*} [Fintype H] [DecidableEq H] (component : Fin D.components → H)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (retained : Finset (Fin r)) (anchor : H → Fin D.components)
    (hanchor : ∀ h, component (anchor h) = h)
    (hconn : ∀ h, D.ConnectedWithin (univ.filter (fun v => component v = h)))
    (horient : ∀ h, ∀ e ∈ D.internalEdges (univ.filter (fun v => component v = h)),
      anchor h ∉ U e)
    (hhigh : ∀ h, ∀ e ∈ D.internalEdges (univ.filter (fun v => component v = h)),
      e ∉ retained)
    (m : Fin D.components → ℝ) (a : Fin D.components → ℂ) (hm : ∀ v, 0 ≤ m v)
    (depth : ℝ) (hdepth0 : 0 ≤ depth)
    (hdepth : ∀ v, ((univ.filter (fun e => v ∈ U e)).card : ℝ) ≤ depth) :
    (∑ h, ∑ v ∈ univ.filter (fun v => component v = h),
      m v * ‖a v - componentAverage component m a h‖ ^ 2) ≤
    depth * ∑ e ∈ univ \ retained, (∑ v ∈ U e, m v) *
      ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2 := by
  let S := fun h => univ.filter (fun v => component v = h)
  let J := fun e : Fin r => ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2
  have hsub (h : H) (v : Fin D.components) :
      (D.internalEdges (S h)).filter (fun e => v ∈ U e) ⊆
        (univ \ retained).filter (fun e => v ∈ U e) := by
    intro e he
    obtain ⟨he', hv'⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hhigh h e he'⟩, hv'⟩
  calc
    _ ≤ ∑ h, ∑ v ∈ S h, m v * ‖a v - a (anchor h)‖ ^ 2 :=
      Finset.sum_le_sum (fun h _ => complex_variance_le_anchor component m a hm h (a (anchor h)))
    _ ≤ ∑ h, ∑ v ∈ S h, depth *
        (m v * ∑ e ∈ (univ \ retained).filter (fun e => v ∈ U e), J e) := by
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro v hv
      have hb := anchor_complex_path_bound D U hside (S h) (hconn h)
        (anchor h) v (by simp [S, hanchor h]) hv (horient h) a depth (hdepth v)
      have hj := Finset.sum_le_sum_of_subset_of_nonneg (hsub h v)
        (fun e _ _ => sq_nonneg ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_left hj (by positivity))) (hm v)
    _ = depth * ∑ e ∈ univ \ retained, (∑ v ∈ U e, m v) * J e := by
      simp only [← Finset.mul_sum, S]
      congr 1
      rw [Finset.sum_fiberwise Finset.univ component]
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [Finset.sum_mul]

/-- The rate and branch-mass caps turn the high-edge variance budget into
the coefficient of (Q.10). -/
theorem high_edge_budget_le_collar_trace (D : MulticurveCutData n r)
    (retained : Finset (Fin r)) (W kappa : Fin r → ℝ)
    (a : Fin D.components → ℂ) (p : Fin r × Fin 2 → ℂ)
    (tau B T energy : ℝ) (htau : 0 < tau) (hB : 0 ≤ B)
    (hW : ∀ e, 0 ≤ W e) (hkappa : ∀ e, 0 ≤ kappa e)
    (hrate : ∀ e ∉ retained, W e ≤ kappa e / tau)
    (hmass : ∀ e, W e ≤ B)
    (hcollar : (∑ e, kappa e * ‖p (e, 0) - p (e, 1)‖ ^ 2) ≤ energy)
    (htrace : (∑ s, ‖p s - a (D.edgeVertex s)‖ ^ 2) ≤ T * energy) :
    (∑ e ∈ univ \ retained, W e *
      ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2) ≤
      (2 / tau + 4 * B * T) * energy := by
  let collar := fun e => kappa e * ‖p (e, 0) - p (e, 1)‖ ^ 2
  let trace := fun e : Fin r =>
    ‖p (e, 0) - a (D.edgeVertex (e, 0))‖ ^ 2 +
      ‖p (e, 1) - a (D.edgeVertex (e, 1))‖ ^ 2
  have htrace' : ∑ e, trace e ≤ T * energy := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, trace] using htrace
  calc
    _ ≤ ∑ e ∈ univ \ retained, ((2 / tau) * collar e + (4 * B) * trace e) := by
      apply Finset.sum_le_sum
      intro e he
      have hlocal := mul_le_mul_of_nonneg_left
        (WP.V5.Stage1.ComplexCutContraction.cut_endpoint_jump_sq_complex D a
          (fun f => p (f, 0)) (fun f => p (f, 1)) e) (hW e)
      have hr := mul_le_mul_of_nonneg_right (hrate e (Finset.mem_sdiff.mp he).2)
        (sq_nonneg ‖p (e, 0) - p (e, 1)‖)
      have hm := mul_le_mul_of_nonneg_right (hmass e) (show 0 ≤ trace e by positivity)
      dsimp only [collar, trace] at hm ⊢
      simp only [div_eq_mul_inv] at hr ⊢
      nlinarith only [hlocal, hr, hm]
    _ ≤ ∑ e, ((2 / tau) * collar e + (4 * B) * trace e) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun e _ _ => by have := hkappa e; positivity)
    _ = (2 / tau) * (∑ e, collar e) + (4 * B) * (∑ e, trace e) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 / tau) * energy + (4 * B) * (T * energy) :=
      add_le_add (mul_le_mul_of_nonneg_left hcollar (by positivity))
        (mul_le_mul_of_nonneg_left htrace' (by positivity))
    _ = _ := by ring

private theorem retained_child_not_mem_internal_side (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (f e : Fin r) (he : e ∈ D.internalEdges (U f)) : childEnd D U f ∉ U e := by
  have hef : e ≠ f := by
    intro hEq
    subst e
    have hEnds := (Finset.mem_filter.mp he).2
    have hx := side_crossing D f (U f) (hside f)
    unfold Xor at hx
    tauto
  have hsub := side_subset_of_internal_edge D root e f (U e) (U f)
    (hside e) (hside f) (hroot e) (hroot f) he
  have hno : parentEnd D U f ∉ U e :=
    fun hv => (child_mem_parent_not D U hside f).2 (hsub hv)
  have hsame := side_mem_iff_of_ne D e f (U e) (hside e) hef.symm
  rcases parent_child_endpoints D U f with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · rw [h₀, h₁] at hsame
    exact fun hv => hno (hsame.mpr hv)
  · rw [h₀, h₁] at hsame
    exact fun hv => hno (hsame.mp hv)

open Classical in
/-- Choose the original root for the central component and the corresponding
retained child's endpoint for each leaf. Every internal edge is oriented
away from the chosen anchor, in the original orientation. -/
private theorem high_component_anchor (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (retained : Finset (Fin r)) (hc : D.ConnectedWithin univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ e ∈ retained, ∀ f ∈ retained, ¬ U e ⊂ U f)
    (h : (highCutGraph D retained).ConnectedComponent) :
    ∃ anchor : Fin D.components, (highCutGraph D retained).connectedComponentMk anchor = h ∧
      ∀ e ∈ D.internalEdges (univ.filter
        (fun v => (highCutGraph D retained).connectedComponentMk v = h)), anchor ∉ U e := by
  let G := highCutGraph D retained
  let p := G.connectedComponentMk
  have hcover : h = p root ∨ ∃ f ∈ retained, h = p (childEnd D U f) := by
    refine SimpleGraph.ConnectedComponent.ind
      (β := fun h => h = p root ∨ ∃ f ∈ retained, h = p (childEnd D U f)) ?_ h
    intro v
    by_cases hmem : ∃ f ∈ retained, v ∈ U f
    · obtain ⟨f, hf, hv⟩ := hmem
      exact Or.inr ⟨f, hf, (SimpleGraph.ConnectedComponent.sound
        ((retained_child_high_reachable_iff D U retained hc hside root
          (fun e _ => hroot e) hnest f hf v).mpr hv)).symm⟩
    · apply Or.inl
      exact (SimpleGraph.ConnectedComponent.sound
        ((highCutGraph_reachable_iff D U retained hc hside root v).mpr
          (fun e he => iff_of_false (hroot e) (fun hv => hmem ⟨e, he, hv⟩)))).symm
  rcases hcover with hc' | ⟨f, hf, hh⟩
  · exact ⟨root, hc'.symm, fun e _ => hroot e⟩
  refine ⟨childEnd D U f, hh.symm, ?_⟩
  have hset : univ.filter (fun v => p v = h) = U f := by
    ext v
    rw [Finset.mem_filter, hh, eq_comm, SimpleGraph.ConnectedComponent.eq]
    simpa only [Finset.mem_univ, true_and] using
      (retained_child_high_reachable_iff D U retained hc hside root
        (fun e _ => hroot e) hnest f hf v)
  intro e he
  change e ∈ D.internalEdges (univ.filter (fun v => p v = h)) at he
  rw [hset] at he
  exact retained_child_not_mem_internal_side D U hside root hroot f e he

open Classical in
/-- The complex form of (Q.10) on the actual connected components after
deleting the retained edges of the original cut tree. -/
theorem actual_high_component_variance_le (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (retained : Finset (Fin r)) (hc : D.ConnectedWithin univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ e ∈ retained, ∀ f ∈ retained, ¬ U e ⊂ U f)
    (m : Fin D.components → ℝ) (a : Fin D.components → ℂ) (hm : ∀ v, 0 ≤ m v)
    (p : Fin r × Fin 2 → ℂ) (kappa : Fin r → ℝ) (hkappa : ∀ e, 0 ≤ kappa e)
    (depth : ℝ) (hdepth : ∀ v, ((univ.filter (fun e => v ∈ U e)).card : ℝ) ≤ depth)
    (tau B T energy : ℝ) (htau : 0 < tau) (hB : 0 ≤ B)
    (hrate : ∀ e ∉ retained, (∑ v ∈ U e, m v) ≤ kappa e / tau)
    (hmass : ∀ e, (∑ v ∈ U e, m v) ≤ B)
    (hcollar : (∑ e, kappa e * ‖p (e, 0) - p (e, 1)‖ ^ 2) ≤ energy)
    (htrace : (∑ s, ‖p s - a (D.edgeVertex s)‖ ^ 2) ≤ T * energy) :
    let component := (highCutGraph D retained).connectedComponentMk
    (∑ h, ∑ v ∈ univ.filter (fun v => component v = h),
      m v * ‖a v - componentAverage component m a h‖ ^ 2) ≤
      depth * (2 / tau + 4 * B * T) * energy := by
  classical
  let G := highCutGraph D retained
  let c := G.connectedComponentMk
  let S := fun h => univ.filter (fun v => c v = h)
  let W := fun e => ∑ v ∈ U e, m v
  have hdepth0 : 0 ≤ depth := (Nat.cast_nonneg _).trans (hdepth root)
  have hs (h : G.ConnectedComponent) :
      ∃ v, c v = h ∧ ∀ e ∈ D.internalEdges (S h), v ∉ U e :=
    high_component_anchor D U hside retained hc root hroot hnest h
  choose anchor hanchor horient using hs
  have hS (h : G.ConnectedComponent) : S h = centralHighVertices D retained (anchor h) := by
    ext v
    simp only [S, centralHighVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    change c v = h ↔ G.Reachable (anchor h) v
    exact ⟨fun hv => SimpleGraph.ConnectedComponent.exact ((hanchor h).trans hv.symm),
      fun hv => (SimpleGraph.ConnectedComponent.sound hv).symm.trans (hanchor h)⟩
  have hconn (h : G.ConnectedComponent) : D.ConnectedWithin (S h) := by
    rw [hS h]
    exact high_component_connectedWithin D retained (anchor h)
  have hhigh (h : G.ConnectedComponent) :
      ∀ e ∈ D.internalEdges (S h), e ∉ retained := by
    rw [hS h]
    exact high_component_internal_edge_not_retained D U hc hside retained (anchor h)
  dsimp only
  calc
    _ ≤ depth * ∑ e ∈ univ \ retained, W e *
        ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2 :=
      component_variance_le_high_edges D c U hside retained anchor hanchor hconn horient hhigh
        m a hm depth hdepth0 hdepth
    _ ≤ depth * ((2 / tau + 4 * B * T) * energy) :=
      mul_le_mul_of_nonneg_left (high_edge_budget_le_collar_trace D retained W kappa a p
        tau B T energy htau hB (fun _ => Finset.sum_nonneg (fun v _ => hm v))
        hkappa hrate hmass hcollar htrace) (by positivity)
    _ = _ := by ring

/-- The original root-to-vertex depth bounds the count of its root-away
sides. Each such side supplies a distinct physical edge of the simple path. -/
theorem root_side_count_le_path_depth (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (hc : D.ConnectedWithin univ) (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (depth : ℝ) (hdepth : ∀ v (p : (graph D).Walk root v), p.IsPath → (p.length : ℝ) ≤ depth)
    (v : Fin D.components) : ((univ.filter (fun e => v ∈ U e)).card : ℝ) ≤ depth := by
  classical
  have hcut : ∀ e, ∃ S, D.IsSide e S := fun e => ⟨U e, hside e⟩
  obtain ⟨p, hp, _⟩ := (graph_isTree D hc hcut).existsUnique_path root v
  let S := univ.filter (fun e => v ∈ U e)
  have hsub : S.image (edgePair D) ⊆ p.edges.toFinset := by
    intro edge hedge
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hedge
    exact List.mem_toFinset.mpr
      ((edge_mem_root_path_iff D U hc hside root v p hp e (hroot e)).mpr (mem_filter.mp he).2)
  calc
    (S.card : ℝ) = ((S.image (edgePair D)).card : ℝ) := by
      rw [Finset.card_image_of_injective _ (edgePair_injective D hcut)]
    _ ≤ (p.edges.toFinset.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (p.length : ℝ) := by rw [List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges]
    _ ≤ depth := hdepth v p hp

/-- Formula (Q.10) on the same option-indexed star as the spectral
comparison. The depth input is the actual path bound of the pruning event. -/
theorem retained_star_component_variance_le (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (U e))
    (retained : Finset (Fin r)) (hc : D.ConnectedWithin univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ e ∈ retained, ∀ f ∈ retained, ¬ U e ⊂ U f)
    (m : Fin D.components → ℝ) (a : Fin D.components → ℂ) (hm : ∀ v, 0 ≤ m v)
    (p : Fin r × Fin 2 → ℂ) (kappa : Fin r → ℝ) (hkappa : ∀ e, 0 ≤ kappa e)
    (depth : ℝ) (hdepth : ∀ v (q : (graph D).Walk root v), q.IsPath → (q.length : ℝ) ≤ depth)
    (tau B T energy : ℝ) (htau : 0 < tau) (hB : 0 ≤ B)
    (hrate : ∀ e ∉ retained, (∑ v ∈ U e, m v) ≤ kappa e / tau)
    (hmass : ∀ e, (∑ v ∈ U e, m v) ≤ B)
    (hcollar : (∑ e, kappa e * ‖p (e, 0) - p (e, 1)‖ ^ 2) ≤ energy)
    (htrace : (∑ s, ‖p s - a (D.edgeVertex s)‖ ^ 2) ≤ T * energy) :
    let component := componentIndex D U retained
    (∑ h, ∑ v ∈ univ.filter (fun v => component v = h),
      m v * ‖a v - componentAverage component m a h‖ ^ 2) ≤
      depth * (2 / tau + 4 * B * T) * energy := by
  classical
  let c := componentIndex D U retained
  let S := fun h => univ.filter (fun v => c v = h)
  let W := fun e => ∑ v ∈ U e, m v
  let anchor (h : Option (Fin retained.card)) :=
    h.elim root (fun j => childEnd D U (selectedEdge retained j))
  have hdisj := disjoint_retained_sides D U retained hside root (fun e _ => hroot e) hnest
  have hanchor (h : Option (Fin retained.card)) : c (anchor h) = h := by
    cases h with
    | none => exact componentIndex_center D U retained root (fun e _ => hroot e)
    | some j => exact (componentIndex_retained_parent_child D U retained hside hdisj j).2
  have hS (h : Option (Fin retained.card)) :
      S h = centralHighVertices D retained (anchor h) := by
    ext v
    simp only [S, centralHighVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      c v = h ↔ c (anchor h) = c v :=
        ⟨fun hv => (hanchor h).trans hv.symm, fun hv => hv.symm.trans (hanchor h)⟩
      _ ↔ _ := componentIndex_eq_iff_high_reachable D U retained hc hside hdisj (anchor h) v
  have hconn (h : Option (Fin retained.card)) : D.ConnectedWithin (S h) := by
    rw [hS h]
    exact high_component_connectedWithin D retained (anchor h)
  have hhigh (h : Option (Fin retained.card)) : ∀ e ∈ D.internalEdges (S h), e ∉ retained := by
    rw [hS h]
    exact high_component_internal_edge_not_retained D U hc hside retained (anchor h)
  have horient (h : Option (Fin retained.card)) : ∀ e ∈ D.internalEdges (S h), anchor h ∉ U e := by
    cases h with
    | none => exact fun e _ => hroot e
    | some j =>
      have hSj : S (some j) = U (selectedEdge retained j) := by
        ext v
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using
          (componentIndex_eq_some_iff D U retained hdisj j v)
      rw [hSj]
      exact retained_child_not_mem_internal_side D U hside root hroot (selectedEdge retained j)
  have hcard := root_side_count_le_path_depth D U hside hc root hroot depth hdepth
  have hdepth0 : 0 ≤ depth := (Nat.cast_nonneg _).trans (hcard root)
  dsimp only
  calc
    _ ≤ depth * ∑ e ∈ univ \ retained, W e *
        ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2 :=
      component_variance_le_high_edges D c U hside retained anchor hanchor hconn horient hhigh
        m a hm depth hdepth0 hcard
    _ ≤ depth * ((2 / tau + 4 * B * T) * energy) :=
      mul_le_mul_of_nonneg_left (high_edge_budget_le_collar_trace D retained W kappa a p
        tau B T energy htau hB (fun _ => Finset.sum_nonneg (fun v _ => hm v))
        hkappa hrate hmass hcollar htrace) hdepth0
    _ = _ := by ring

end WP.V5.Stage1.PruningComponentVariance

namespace WP.V5.Stage1.PruningCutTreeBasic

open Set MeasureTheory Finset WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.RandomGeometry.PlanarCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.ActualNativeCoreTrace
open WP.V5.Stage1.PruningComponentMass WP.V5.Stage1.PruningComponentVariance
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.SourceBranchArea WP.V5.Stage1.ActualWeightedCoreTrace
open scoped BigOperators UpperHalfPlane MatrixGroups

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "M" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance varianceDiscrete : DiscreteTopology l.group := source_lift_discrete (M).surface l
local instance varianceFree : IsCancelSMul l.group ℍ := source_lift_free (M).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece M hc l F₀ HS₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

set_option maxHeartbeats 1800000 in
-- The proof identifies the masses of the cut chambers in the original SL lift.
/-- The physical Q.10 variance follows from the trace and collar bounds on
    the same cut, with the actual retained edges and masked masses. -/
theorem original_retained_component_variance_le_from_observation_bounds
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage M hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (depth : ℝ) (hdepth : ∀ v (q : (graph (T.cut o)).Walk root v), q.IsPath →
      (q.length : ℝ) ≤ depth)
    (b γ τ K : ℝ) (hb : 0 < b) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ i, H.length (κ i) < b)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤
      ENNReal.ofReal (2 * Real.pi * K))
    (a : Fin (T.cut o).components → ℂ) (obs : Fin k × Fin 2 → ℂ)
    (energy : ℝ)
    (hCollar : (∑ i, conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b) *
      ‖obs (i, 0) - obs (i, 1)‖ ^ 2) ≤ energy)
    (hTrace : (∑ s, ‖obs s - a ((T.cut o).edgeVertex s)‖ ^ 2) ≤
      (10 / (b * γ)) * energy) :
    let retained :=
      retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let c := componentIndex (T.cut o) side retained
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    (∀ i ∈ retained, ∀ j ∈ retained, ¬ side i ⊂ side j) →
      (∑ h, ∑ v ∈ Finset.univ.filter (fun v => c v = h),
        m v * ‖a v - componentAverage c m a h‖ ^ 2) ≤
        depth * (2 / τ + 4 * (2 * Real.pi * K) * (10 / (b * γ))) * energy := by
  classical
  dsimp only
  intro hnest
  let mask := actualTrimmedAmbient l.group F b
  let retained := retainedSourceEdges A T AC o X κ l p side mask b τ
  let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
  let c := fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
  let hs := PrimitiveTransport.mappedFiniteCut_simple (M).surface hc (M).curves l F₀ HS₀
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (M).surface hc (M).curves l F₀ HD₀
  let finite := source_lift_finite_area (M).surface hc l
  let ν := fun i => ConvexDomain.canonicalArea (pieceGroup l.group F (p i))
    (pieceDomain l.group F (p i)) ((closedPieceAmbientMap l.group F (p i)) ⁻¹' mask)
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (M).surface hc (M).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen i
  have hν (i : Fin (T.cut o).components) : ν i ≠ ⊤ :=
    ne_top_of_le_ne_top (finiteCutQuotientSurface l.group finite F hs hd (p i) (hp i)).finite_area
      (measure_mono (subset_univ _))
  have hm_eq (i : Fin (T.cut o).components) : m i = (ν i).toReal :=
    nativeMaskedMeasure_mass A T AC o X κ l p b i
  have hm (i : Fin (T.cut o).components) : 0 < m i := by
    rw [hm_eq]
    exact ENNReal.toReal_pos
      (actual_piece_trimmed_mass_pos l.group F hs hd (p i) (hp i) finite b hb.le hF hsmall).ne'
      (hν i)
  have hW (i : Fin k) : nativeSideMass A T AC o X κ l p (side i) mask =
      ∑ v ∈ side i, m v := by
    change (∑ v ∈ side i, ν v).toReal = _
    rw [ENNReal.toReal_sum (fun v _ => hν v)]
    simp only [hm_eq]
  have hc' (i : Fin k) : 0 < c i := div_pos (H.length_pos _)
    (fullResistance_pos _ (physicalTrimmingRadius_pos _ b (H.length_pos _) (hlen i)))
  have hrate (i : Fin k) (hi : i ∉ retained) : (∑ v ∈ side i, m v) ≤ c i / τ := by
    have hpos : 0 < ∑ v ∈ side i, m v :=
      Finset.sum_pos (fun v _ => hm v) (hside i).1
    have hlt : τ < c i / (∑ v ∈ side i, m v) := by
      apply lt_of_not_ge
      intro hle
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hW]; exact ⟨hpos, hle⟩⟩)
    exact (le_div_iff₀ hτ).mpr (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hpos).mp hlt).le)
  have hcap (i : Fin k) : (∑ v ∈ side i, m v) ≤ 2 * Real.pi * K := by
    rw [← hW]
    have hle : (∑ v ∈ side i, ν v) ≤ ENNReal.ofReal (2 * Real.pi * K) := by
      calc
        _ ≤ ∑ v ∈ side i, ConvexDomain.canonicalArea (pieceGroup l.group F (p v))
            (pieceDomain l.group F (p v)) univ := by
          exact Finset.sum_le_sum (fun v _ => measure_mono (subset_univ _))
        _ = ∑ v ∈ side i, (R v).model.surface.area univ := by
          exact Finset.sum_congr rfl (fun v _ => original_component_native_area
            A T AC Cuts o X κ hκ l v (p v) (hp v) (hY v))
        _ ≤ _ := harea i
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hle'
    exact hle'
  exact retained_star_component_variance_le (T.cut o) side hside retained (T.cut_connected o)
    root hroot hnest m _ (fun i => (hm i).le) _ c (fun i => (hc' i).le) depth hdepth
    τ (2 * Real.pi * K) (10 / (b * γ)) _ hτ (by positivity) hrate hcap hCollar hTrace

set_option maxHeartbeats 1800000 in
-- The proof identifies the masses of the cut chambers in the original SL lift.
/-- Q.10 for the original Q.9 observations and the retained star on the same
physical pieces. The branch caps and root-path bound use the original cut. -/
theorem original_retained_component_variance_le_from_basic
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage M hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (depth : ℝ) (hdepth : ∀ v (q : (graph (T.cut o)).Walk root v), q.IsPath →
      (q.length : ℝ) ≤ depth)
    (b γ τ K : ℝ) (hb : 0 < b) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ i, H.length (κ i) < b)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤
      ENNReal.ofReal (2 * Real.pi * K))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (f : OrbitSurface l.group → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable l.group f)
    (hbasic : OriginalCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b γ hG f hf) :
    let retained :=
      retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let c := componentIndex (T.cut o) side retained
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.2.toLp f)
    let energy := (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f)).toReal
    (∀ i ∈ retained, ∀ j ∈ retained, ¬ side i ⊂ side j) →
      (∑ h, ∑ v ∈ Finset.univ.filter (fun v => c v = h),
        m v * ‖a v - componentAverage c m a h‖ ^ 2) ≤
        depth * (2 / τ + 4 * (2 * Real.pi * K) * (10 / (b * γ))) * energy := by
  exact original_retained_component_variance_le_from_observation_bounds
    A T AC Cuts o X κ hκ l p hp hY side hside root hroot depth hdepth b γ τ K
    hb hτ hK hsmall hlen harea
    (ambientCoreMeanMap A T AC o X κ l p hp b (hf.2.toLp f))
    (originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b f)
    (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f)).toReal
    hbasic.2.2 hbasic.2.1

end WP.V5.Stage1.PruningCutTreeBasic
