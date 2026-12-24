import Papers.WP.Proof.Combinatorics.LeadingCompact.Series

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingCompact
open Set Filter WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
variable {r q : ℕ}

/-- Uniform cap insertion at each ORIGINAL leading candidate. Cap degree
one and root degree c are derived from the actual original graph guards.
The extraction retains signed a0-c and the full negative-index zero branch. -/
theorem original_candidate_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h) (a0 : ℕ)
    (a d : ℝ) (ha : 0<a) (hd : d<xCritical) (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a d →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
        |candidateNormalized P G S U root g n a0 x-
          capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
            (primitiveSaddleX g n)|≤ε := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := candidate_cap_degrees_one S hS U hU h root hr
  have hc' : S.degree root=1 ∨ S.degree root=2 := by
    rw [candidate_root_degree S hS U hU h hCover root hr]
    exact hc
  obtain ⟨M,hM⟩ := WP.V5.Stage1.CompactCapRoot.actual_compact_cap_root_uniform P G
    (capVertices U root).card (capDegrees S U root)
    (fun j => by rw [hdeg j]) (fun j => by rw [hdeg j];norm_num) a0 (S.degree root) hc'
    a d ha hd L0 hL0 ε hε
  refine ⟨M,?_⟩
  intro g n hg hn hx x hbox
  rw [candidate_normalized_eq P G S U root (candidate_outside S U h root hr)]
  exact hM g n hg hn hx (capLengths S U root x)
    (fun j t => original_physical_lengths_box S L0 x hbox _ t)
    (physicalLengths S x root) (original_physical_lengths_box S L0 x hbox root)

/-- A single threshold precedes EVERY original root candidate as well as
g,n and all original edge lengths; no candidate-dependent threshold or
root enumeration/equivalent premise remains. Empty candidate sets included. -/
theorem all_original_candidates_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U) (a0 : ℕ)
    (a d : ℝ) (ha : 0<a) (hd : d<xCritical) (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a d →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
      ∀ root∈leadingCandidates S U h,
        |candidateNormalized P G S U root g n a0 x-
          capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
            (primitiveSaddleX g n)|≤ε := by
  have hEach (root : Fin q) : ∃ M : ℕ, root∈leadingCandidates S U h →
      ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a d →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
        |candidateNormalized P G S U root g n a0 x-
          capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
            (primitiveSaddleX g n)|≤ε := by
    by_cases hr : root∈leadingCandidates S U h
    · obtain ⟨M,hM⟩ := original_candidate_uniform P G S hS U hc h hCover root hr a0 a d ha hd L0 hL0 ε hε
      exact ⟨M,fun _ => hM⟩
    · exact ⟨0,fun hh => (hr hh).elim⟩
  choose Ms hMs using hEach
  refine ⟨Finset.univ.sup Ms,?_⟩
  intro g n hg hn hx x hbox root hr
  have hle : Ms root≤Finset.univ.sup Ms := Finset.le_sup (Finset.mem_univ root)
  exact hMs root hr g n (hle.trans hg) (hle.trans hn) hx x hbox

/-- Sequential actual-graph coefficient consequence. Neither the original
edge-length array nor the compact parent saddle is required to converge. -/
theorem original_candidate_varying (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h) (a0 : ℕ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a d)
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => candidateNormalized P G S U root (gs j) (ns j) a0 (xs j)-
      capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root (xs j))
        (primitiveSaddleX (gs j) (ns j))) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := original_candidate_uniform P G S hS U hc h hCover root hr a0 a d ha hd L0 hL0 (ε/2) (half_pos hε)
  filter_upwards [hg.eventually_ge_atTop M,hn.eventually_ge_atTop M,hx] with j hgj hnj hxj
  rw [Real.dist_eq,sub_zero]
  exact (hM _ _ hgj hnj hxj _ (hbox j)).trans_lt (half_lt_self hε)

end WP.V5.Stage1.LeadingCompact
