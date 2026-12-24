import Papers.WP.Proof.Combinatorics.LeadingLimit.Final
import Papers.WP.Proof.Combinatorics.ParentBudget.Rate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingLimit
open Set Filter WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.RootedNonleading WP.V5.Stage1.RootedLeading
open WP.V5.Stage1.ParentBudget WP.V5.Stage1.CarrierCut
variable {r q : ℕ}

/-- Original full genus/cusp kernel partition with no allocation omitted. -/
theorem original_kernel_partition (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (g n : ℕ) (x : Fin r → ℝ) :
    jointKernel P G S U h d g n x=
      leadingKernel (G:=G) S U h d x (g:=g) (n:=n)+nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n) := by
  unfold jointKernel leadingKernel nonleadingKernel nonleadingGenusFamily
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- TRUE complete nonleading original genus/cusp kernel is o(n^c) under
only the source positive finite density conditions, full moving edge box. -/
theorem actual_nonleading_kernel_fixed_density (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => (nonleadingKernel (G:=G) S U h d (xs j) (g:=gs j) (n:=ns j)/
      cuspVolume G (gs j) (ns j))/(ns j : ℝ)^U.card) atTop (𝓝 (0 : ℝ)) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  obtain ⟨c,N,_hc,hN,hbudget⟩ := compact_parent_density_budget a b ha hb
  obtain ⟨C,M,_hC,_hM,g0,hbound⟩ := actual_nonleading_kernel_bound P G S hS U hc hCover h d hRoot
    L0 hL0 a b N ha hb hN
  have hrate := (actual_compact_nonleading_scale gs ns hg hn a b ha hb hcompact U.card hc).const_mul C
  simp only [mul_zero] at hrate
  apply squeeze_zero_norm' _ hrate
  filter_upwards [hg.eventually_ge_atTop (max g0 (Nat.ceil M+2)),
      hn.eventually_ge_atTop (max (∑ i∈U, d i) (Nat.ceil M+2)),hcompact] with j hgj hnj hxj
  have hg0 : g0≤gs j := (le_max_left _ _).trans hgj
  have hgc : Nat.ceil M+2≤gs j := (le_max_right _ _).trans hgj
  have hnc : Nat.ceil M+2≤ns j := (le_max_right _ _).trans hnj
  have hNcusps : (∑ i∈U, d i)≤ns j := (le_max_left _ _).trans hnj
  have hsize : M ≤ min (2*(gs j : ℝ)-1) ((ns j-1 : ℕ) : ℝ) := by
    have hm := Nat.le_ceil M
    have hgR : (Nat.ceil M : ℝ)+2≤gs j := by exact_mod_cast hgc
    refine le_min (by linarith) ?_
    exact hm.trans (by exact_mod_cast (show Nat.ceil M≤ns j-1 by omega))
  have hng := (hbudget (gs j) (ns j) (by omega) (by omega) hxj).2
  have he := hbound (gs j) (ns j) hg0 hNcusps hsize hng hxj (xs j) (hbox j)
  have hpw : 0≤(ns j : ℝ)^U.card := pow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg he.1 hpw)]
  exact (div_le_div_of_nonneg_right he.2 hpw).trans_eq (by ring)

/-- COMPLETE original genus/cusp allocation kernel tends to the literal
fixed-density planar root/cap model in source n^c scale, with ALL exterior
genera, original cusp labels and moving full-box physical lengths retained.
No target error, expected-limit, graph-certificate or decorated WP input. -/
theorem actual_complete_kernel_fixed_density (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => (jointKernel P G S U h d (gs j) (ns j) (xs j)/cuspVolume G (gs j) (ns j))/
      (ns j : ℝ)^U.card-fixedModel P G S U h d lam (xs j)) atTop (𝓝 (0 : ℝ)) := by
  have hl := actual_leading_kernel_fixed_density P G S hS U hc h d hRoot hCover gs ns hg lam hlam hd L0 hL0 xs hbox
  have hn := actual_nonleading_kernel_fixed_density P G S hS U hc h d hRoot hCover gs ns hg lam hlam hd L0 hL0 xs hbox
  have ht := hl.add hn
  simp only [add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  dsimp only
  rw [original_kernel_partition P G S U h d (gs j) (ns j) (xs j)]
  ring

end WP.V5.Stage1.LeadingLimit
