import Papers.WP.Proof.Combinatorics.LeadingCompact.Transfer
import Papers.WP.Proof.Combinatorics.LeadingCompact.Amplitude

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

/-- The source's fixed finite ORIGINAL root model, using actual planar cap
values and actual selected volume factors. Parent parameters are kept at
their current values; no extra density-limit assumption is hidden here. -/
def leadingModel (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (x : Fin r → ℝ) : ℝ :=
  ∑ root∈leadingCandidates S U h, sourceAmplitude P G S U h d root g n x*
    capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
      (primitiveSaddleX g n)

/-- TRUE source-scale o(n^c), uniform before all g,n and original edge
lengths. The amplitude bound is proved internally from actual volumes and
compactness, not introduced as a premise or an error/sup-finiteness field. -/
theorem actual_leading_normalized_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a b →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
      |(WP.V5.Stage1.RootedLeading.leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/
          (n : ℝ)^U.card-leadingModel P G S U h d g n x/(n : ℝ)^U.card|≤ε := by
  obtain ⟨B,hB,hamp⟩ := actual_source_amplitudes_bound P G S hS U hc h d hRoot hCover a b ha L0 hL0
  let D : ℝ := (q : ℝ)*B+1
  have hD : 0<D := by dsimp only [D];positivity
  obtain ⟨M,hM⟩ := actual_leading_kernel_uniform P G S hS U hc h d hRoot hCover a b ha hb L0 hL0
    (ε/D) (div_pos hε hD)
  refine ⟨M+2,?_⟩
  intro g n hg hn hx x hbox
  have he := hM g n (by omega) (by omega) hx x hbox
  have hcard : ((leadingCandidates S U h).card : ℝ)≤q := by
    exact_mod_cast (show (leadingCandidates S U h).card≤q from
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
  have hpow : 0<(n : ℝ)^U.card := pow_pos (by exact_mod_cast (show 0<n by omega)) _
  have hsum : (∑ root∈leadingCandidates S U h, |sourceAmplitude P G S U h d root g n x|)≤D*(n : ℝ)^U.card := by
    calc
      _ ≤ ∑ _root∈leadingCandidates S U h, B*(n : ℝ)^U.card :=
        Finset.sum_le_sum (fun root hr => hamp g n hx x hbox root hr)
      _ = ((leadingCandidates S U h).card : ℝ)*B*(n : ℝ)^U.card := by simp only [Finset.sum_const,nsmul_eq_mul];ring
      _ ≤ D*(n : ℝ)^U.card := mul_le_mul_of_nonneg_right
        (by dsimp only [D];nlinarith [mul_le_mul_of_nonneg_right hcard hB.le]) hpow.le
  have herror : |WP.V5.Stage1.RootedLeading.leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n-
      leadingModel P G S U h d g n x|≤ε*(n : ℝ)^U.card := by
    exact he.trans ((mul_le_mul_of_nonneg_left hsum (div_pos hε hD).le).trans_eq (by
      rw [←mul_assoc,div_mul_cancel₀ _ hD.ne']))
  rw [←sub_div,abs_div,abs_of_pos hpow]
  exact (div_le_iff₀ hpow).mpr herror

/-- Actual original leading kernel at source scale, with arbitrary moving
edge arrays and only eventual compact parent saddles. -/
theorem actual_leading_normalized_varying (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => (WP.V5.Stage1.RootedLeading.leadingKernel (G:=G) S U h d (xs j) (g:=gs j) (n:=ns j)/
      cuspVolume G (gs j) (ns j))/(ns j : ℝ)^U.card-
        leadingModel P G S U h d (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := actual_leading_normalized_uniform P G S hS U hc h d hRoot hCover a b ha hb L0 hL0 (ε/2) (half_pos hε)
  filter_upwards [hg.eventually_ge_atTop M,hn.eventually_ge_atTop M,hx] with j hgj hnj hxj
  rw [Real.dist_eq,sub_zero]
  exact (hM _ _ hgj hnj hxj _ (hbox j)).trans_lt (half_lt_self hε)

end WP.V5.Stage1.LeadingCompact
