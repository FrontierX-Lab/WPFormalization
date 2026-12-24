import Papers.WP.Proof.RandomGeometry.PlanarCutTreeOrientation
import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.Paths
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedCentralComponent

/-! The finite-tree endpoint functional and its exact squared energy-dual
norm used in (Q.7). Conductances and masses are on the original cut data. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.PruningAttachmentDual
open Set Finset WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CutTreeContraction

variable {n r : ℕ} (D : MulticurveCutData n r)
  (U : Fin r → Finset (Fin D.components)) (V : Finset (Fin D.components))

/-- Oriented physical difference, using the parent and child of the
root-avoiding side of the original edge. -/
def rootedJump (a : Fin D.components → ℝ) (e : Fin r) : ℝ :=
  a (childEnd D U e) - a (parentEnd D U e)

private lemma rootedJump_sq (a : Fin D.components → ℝ) (e : Fin r) :
    rootedJump D U a e ^ 2 = edgeJump D a e ^ 2 := by
  rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · rw [rootedJump, edgeJump, h₀, h₁]
  · rw [rootedJump, edgeJump, h₀, h₁]
    ring

/-- A potential on original vertices realizing specified outward
differences on all edges internal to the component. -/
def potential (j : Fin r → ℝ) (v : Fin D.components) : ℝ :=
  ∑ e ∈ D.internalEdges V, if v ∈ U e then j e else 0

/-- Every edge has its own independent difference coordinate. -/
theorem rootedJump_potential (hside : ∀ e, D.IsSide e (U e))
    (j : Fin r → ℝ) (e : Fin r) (he : e ∈ D.internalEdges V) :
    rootedJump D U (potential D U V j) e = j e := by
  classical
  obtain ⟨hc, hp⟩ := child_mem_parent_not D U hside e
  unfold rootedJump potential
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e]
  · simp [hc, hp]
  · intro f _ hfe
    have heq : childEnd D U e ∈ U f ↔ parentEnd D U e ∈ U f := by
      have hh := side_mem_iff_of_ne D f e (U f) (hside f) hfe.symm
      rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
      · simpa only [h₀, h₁] using hh.symm
      · simpa only [h₀, h₁] using hh
    by_cases hc' : childEnd D U e ∈ U f
    · simp [hc', heq.mp hc']
    · simp [hc', mt heq.mpr hc']
  · exact fun hn => (hn he).elim

/-- Exact telescoping in the orientation determined by the root. -/
theorem value_sub_root_eq_potential (hside : ∀ e, D.IsSide e (U e))
    (hconn : D.ConnectedWithin V)
    (root : Fin D.components) (hr : root ∈ V) (hroot : ∀ e, root ∉ U e)
    (a : Fin D.components → ℝ) (v : Fin D.components) (hv : v ∈ V) :
    a v - a root = potential D U V (rootedJump D U a) v := by
  classical
  let p := potential D U V (rootedJump D U a)
  have hzero : p root = 0 := by simp [p, potential, hroot]
  have hw := hconn.2 root hr v hv
  clear hv
  have hc : a v - p v = a root - p root := by
    induction hw with
    | refl => rfl
    | @tail x y _ hadj ih =>
      obtain ⟨hx, hy, e, he⟩ := hadj
      have hmem : e ∈ D.internalEdges V := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨ha ▸ hx, hb ▸ hy⟩
        · exact ⟨hb ▸ hy, ha ▸ hx⟩
      have hj := rootedJump_potential D U V hside (rootedJump D U a) e hmem
      change p (childEnd D U e) - p (parentEnd D U e) =
        a (childEnd D U e) - a (parentEnd D U e) at hj
      rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
      · rw [← h₀, ← h₁] at hj
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hj <;> linarith
      · rw [← h₀, ← h₁] at hj
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hj <;> linarith
  change a v - a root = p v
  linarith

/-- Descendant mass within this component, in the actual root-away side
of the original edge. -/
def componentDescendantMass (m : Fin D.components → ℝ) (e : Fin r) : ℝ :=
  ∑ v ∈ V, if v ∈ U e then m v else 0

/-- The value at the attachment minus the component mass mean. -/
def centeredAttachment (m a : Fin D.components → ℝ) (v : Fin D.components) : ℝ :=
  a v - (∑ x ∈ V, m x * a x) / (∑ x ∈ V, m x)

/-- Root-to-attachment path indicator minus the descendant mass fraction. -/
def attachmentCoefficient (m : Fin D.components → ℝ) (v : Fin D.components) (e : Fin r) : ℝ :=
  (if v ∈ U e then 1 else 0) - componentDescendantMass D U V m e / (∑ x ∈ V, m x)

/-- Centering a telescoping edge expansion restricts its mass average
to the given vertex set, with the same original edge coordinates. -/
theorem centeredAttachment_eq_sum_of_telescopes
    (edges : Finset (Fin r)) (a m : Fin D.components → ℝ)
    (root : Fin D.components) (hM : 0 < ∑ x ∈ V, m x)
    (htel : ∀ x ∈ V, a x - a root =
      ∑ e ∈ edges, if x ∈ U e then rootedJump D U a e else 0)
    (v : Fin D.components) (hv : v ∈ V) :
    centeredAttachment D V m a v =
      ∑ e ∈ edges, attachmentCoefficient D U V m v e * rootedJump D U a e := by
  classical
  let J := rootedJump D U a
  have hweight : (∑ x ∈ V, m x * (a x - a root)) =
      ∑ e ∈ edges, componentDescendantMass D U V m e * J e := by
    calc
      _ = ∑ x ∈ V, ∑ e ∈ edges, (if x ∈ U e then m x else 0) * J e := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [htel x hx, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hm : x ∈ U e <;> simp [hm, J]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        exact (Finset.sum_mul ..).symm
  have hmean : centeredAttachment D V m a v = (a v - a root) -
      (∑ x ∈ V, m x * (a x - a root)) / (∑ x ∈ V, m x) := by
    unfold centeredAttachment
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [hM.ne']
    ring
  rw [hmean, htel v hv, hweight, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold attachmentCoefficient
  change _ = _ * J e
  by_cases h : v ∈ U e <;> simp [h, div_eq_mul_inv] <;> ring

/-- The actual centered evaluation in the root-away coordinates. -/
theorem centeredAttachment_eq_sum (hside : ∀ e, D.IsSide e (U e))
    (hconn : D.ConnectedWithin V)
    (root : Fin D.components) (hr : root ∈ V) (hroot : ∀ e, root ∉ U e)
    (m a : Fin D.components → ℝ) (hM : 0 < ∑ x ∈ V, m x)
    (v : Fin D.components) (hv : v ∈ V) :
    centeredAttachment D V m a v =
      ∑ e ∈ D.internalEdges V, attachmentCoefficient D U V m v e * rootedJump D U a e :=
  centeredAttachment_eq_sum_of_telescopes D U V (D.internalEdges V) a m root hM
    (value_sub_root_eq_potential D U V hside hconn root hr hroot a) v hv

/-- The original component energy in the physical edge coordinates. -/
def highComponentEnergy (kappa : Fin r → ℝ) (a : Fin D.components → ℝ) : ℝ :=
  ∑ e ∈ D.internalEdges V, kappa e * edgeJump D a e ^ 2

/-- The energy-dual squared norm of the centered attachment is attained at
the potential with edge differences equal to coefficient/conductance. The
least nonnegative constant formulation includes a singleton component. -/
theorem centeredAttachment_squared_dual_norm (hside : ∀ e, D.IsSide e (U e))
    (hconn : D.ConnectedWithin V)
    (root : Fin D.components) (hr : root ∈ V) (hroot : ∀ e, root ∉ U e)
    (m : Fin D.components → ℝ) (hM : 0 < ∑ x ∈ V, m x)
    (v : Fin D.components) (hv : v ∈ V) (kappa : Fin r → ℝ)
    (hk : ∀ e ∈ D.internalEdges V, 0 < kappa e) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ a : Fin D.components → ℝ,
      (centeredAttachment D V m a v) ^ 2 ≤ C * highComponentEnergy D V kappa a}
      (∑ e ∈ D.internalEdges V, (attachmentCoefficient D U V m v e) ^ 2 / kappa e) := by
  classical
  let S := D.internalEdges V
  let c := attachmentCoefficient D U V m v
  let C := ∑ e ∈ S, (c e) ^ 2 / kappa e
  have hC : 0 ≤ C := Finset.sum_nonneg (fun e he => div_nonneg (sq_nonneg _) (hk e he).le)
  have henergy (a : Fin D.components → ℝ) : highComponentEnergy D V kappa a =
      ∑ e ∈ S, kappa e * rootedJump D U a e ^ 2 := by
    unfold highComponentEnergy
    simp only [rootedJump_sq, S]
  refine ⟨⟨hC, ?_⟩, ?_⟩
  · intro a
    rw [centeredAttachment_eq_sum D U V hside hconn root hr hroot m a hM v hv, henergy]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun e he => div_nonneg (sq_nonneg (c e)) (hk e he).le)
      (fun e he => mul_nonneg (hk e he).le (sq_nonneg (rootedJump D U a e)))
      (fun e he => by
        apply le_of_eq
        rw [mul_pow]
        field_simp [(hk e he).ne'])
  · intro B hB
    obtain ⟨hB₀, hB⟩ := hB
    let witness := potential D U V (fun e => c e / kappa e)
    have hj e (he : e ∈ S) : rootedJump D U witness e = c e / kappa e :=
      rootedJump_potential D U V hside _ e he
    have hEval : centeredAttachment D V m witness v = C := by
      rw [centeredAttachment_eq_sum D U V hside hconn root hr hroot m witness hM v hv]
      apply Finset.sum_congr rfl
      intro e he
      rw [hj e he]
      change c e * (c e / kappa e) = c e ^ 2 / kappa e
      ring
    have hEnergy : highComponentEnergy D V kappa witness = C := by
      rw [henergy]
      apply Finset.sum_congr rfl
      intro e he
      rw [hj e he]
      field_simp [(hk e he).ne']
    have h := hB witness
    rw [hEval, hEnergy] at h
    change C ≤ B
    rcases hC.eq_or_lt with hzero | hpos
    · rwa [← hzero]
    · have hh := (le_div_iff₀ hpos).mpr (by simpa only [pow_two] using h : C * C ≤ B * C)
      rwa [mul_div_cancel_right₀ _ hpos.ne'] at hh

section HighComponent

open WP.V5.Stage1.PruningRetainedGoodEvent

/-- Crossing a root-avoiding side is equivalent to the physical edge
occurring on the actual unique simple root-to-vertex path. -/
theorem edge_mem_root_path_iff
    (hc : D.ConnectedWithin Finset.univ) (hside : ∀ e, D.IsSide e (U e))
    (root v : Fin D.components) (p : (graph D).Walk root v) (hp : p.IsPath)
    (e : Fin r) (hroot : root ∉ U e) :
    edgePair D e ∈ p.edges ↔ v ∈ U e := by
  classical
  let G := (graph D).deleteEdges {edgePair D e}
  have hgraph : highCutGraph D {e} = G := by simp [highCutGraph, G]
  have hreach : G.Reachable root v ↔ v ∉ U e := by
    rw [← hgraph, highCutGraph_reachable_iff D U {e} hc hside]
    simp [hroot]
  constructor
  · intro he
    by_contra hv
    obtain ⟨q⟩ := hreach.mpr hv
    let hle : G ≤ graph D := (graph D).deleteEdges_le _
    have htree := graph_isTree D hc (fun e => ⟨U e, hside e⟩)
    have heq := (htree.existsUnique_path root v).unique (q.toPath.isPath.mapLe hle) hp
    have hq : edgePair D e ∈ (q.toPath : G.Walk root v).edges := by
      rw [← SimpleGraph.Walk.edges_mapLe_eq_edges hle, heq]
      exact he
    have hmem := (q.toPath : G.Walk root v).edges_subset_edgeSet hq
    rw [show G = (graph D).deleteEdges {edgePair D e} from rfl,
      SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 (Set.mem_singleton _)
  · intro hv
    by_contra he
    exact (hreach.mp ⟨p.toDeleteEdge _ he⟩) hv

/-- The side of each original edge facing away from the chosen component
root. This also applies when the component does not contain the genus root. -/
def rootAwaySides (root : Fin D.components) (e : Fin r) : Finset (Fin D.components) :=
  if root ∈ U e then Finset.univ \ U e else U e

private theorem rootAwaySides_spec (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (e : Fin r) :
    D.IsSide e (rootAwaySides D U root e) ∧ root ∉ rootAwaySides D U root e := by
  by_cases h : root ∈ U e
  · refine ⟨?_, by simp [rootAwaySides, h]⟩
    simpa only [rootAwaySides, ite_eq_left h] using
      WP.V5.Stage1.TreeSides.side_complement D e (U e) (hside e)
  · exact ⟨by simpa [rootAwaySides, h] using hside e, by simp [rootAwaySides, h]⟩

/-- The original cut incidence restricted to a high-edge component is
connected. In particular no assumed family of root paths is needed. -/
theorem high_component_connectedWithin (E : Finset (Fin r)) (root : Fin D.components) :
    D.ConnectedWithin (centralHighVertices D E root) := by
  let V := centralHighVertices D E root
  let G := highCutGraph D E
  have hmem (v : Fin D.components) : v ∈ V ↔ G.Reachable root v := by
    simp [V, G, centralHighVertices]
  refine ⟨⟨root, (hmem root).mpr SimpleGraph.Reachable.rfl⟩, ?_⟩
  intro a ha b hb
  have hr := (hmem a).mp ha
  have hp := hr.symm.trans ((hmem b).mp hb)
  clear hb
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  induction hp with
  | refl => exact .refl
  | @tail x y hw he ih =>
    have hax : G.Reachable a x := by
      rw [SimpleGraph.reachable_iff_reflTransGen]
      exact hw
    have hx := hr.trans hax
    have hy := hx.trans he.reachable
    have hAdj := ((graph D).deleteEdges_le (edgePair D '' (↑E : Set (Fin r)))) he
    exact ih.tail ⟨(hmem x).mpr hx, (hmem y).mpr hy, hAdj.2⟩

/-- Every original edge internal to a high-edge component really is high. -/
theorem high_component_internal_edge_not_retained
    (hc : D.ConnectedWithin Finset.univ) (hside : ∀ e, D.IsSide e (U e))
    (E : Finset (Fin r)) (root : Fin D.components)
    (e : Fin r) (he : e ∈ D.internalEdges (centralHighVertices D E root)) :
    e ∉ E := by
  intro hm
  obtain ⟨h₀, h₁⟩ := (Finset.mem_filter.mp he).2
  have hReach₀ : (highCutGraph D E).Reachable root (D.edgeVertex (e, 0)) := by
    simpa [centralHighVertices] using h₀
  have hReach₁ : (highCutGraph D E).Reachable root (D.edgeVertex (e, 1)) := by
    simpa [centralHighVertices] using h₁
  have hiff := (highCutGraph_reachable_iff D U E hc hside _ _).mp
    (hReach₀.symm.trans hReach₁) e hm
  have hcross := side_crossing D e (U e) (hside e)
  unfold Xor at hcross
  tauto

/-- The exact squared dual norm on the actual component left by deleting
the retained edges of the original cut. -/
theorem high_component_centered_attachment_squared_dual_norm
    (hside : ∀ e, D.IsSide e (U e)) (E : Finset (Fin r))
    (root : Fin D.components) (m : Fin D.components → ℝ)
    (hM : 0 < ∑ x ∈ centralHighVertices D E root, m x)
    (v : Fin D.components) (hv : v ∈ centralHighVertices D E root)
    (kappa : Fin r → ℝ)
    (hk : ∀ e ∈ D.internalEdges (centralHighVertices D E root), 0 < kappa e) :
    let V := centralHighVertices D E root
    let U' := rootAwaySides D U root
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ a : Fin D.components → ℝ,
      (centeredAttachment D V m a v) ^ 2 ≤ C * highComponentEnergy D V kappa a}
      (∑ e ∈ D.internalEdges V, (attachmentCoefficient D U' V m v e) ^ 2 / kappa e) := by
  have hr : root ∈ centralHighVertices D E root := by
    simp [centralHighVertices]
  exact centeredAttachment_squared_dual_norm D (rootAwaySides D U root) _
    (fun e => (rootAwaySides_spec D U hside root e).1)
    (high_component_connectedWithin D E root) root hr
    (fun e => (rootAwaySides_spec D U hside root e).2) m hM v hv kappa hk

end HighComponent

end WP.V5.Stage1.PruningAttachmentDual
