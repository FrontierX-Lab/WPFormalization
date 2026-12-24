import Papers.WP.Proof.Combinatorics.LeadingCompact.Source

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

/-- Actual original leading kernel factorization, uniformly for ALL
original candidates and the complete physical edge box. The error is
bounded by epsilon times the literal computed source amplitude; it is not
supplied as a field. Inherited-cusp overflow remains exactly zero. -/
theorem actual_candidate_kernel_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a b →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
      ∀ root∈leadingCandidates S U h,
        |rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n-
          sourceAmplitude P G S U h d root g n x*
            capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
              (primitiveSaddleX g n)|≤ε*|sourceAmplitude P G S U h d root g n x| := by
  obtain ⟨M,hM⟩ := all_original_candidates_uniform P G S hS U hc h hCover (∑ i∈U, d i) a b ha hb L0 hL0 ε hε
  refine ⟨M+2,?_⟩
  intro g n hg hn hx x hbox root hr
  have he := actual_candidate_kernel_factor P G S hS U hc h d hRoot hCover root hr g n
    (by omega) (by omega) x (fun e => (hbox e).1)
  rw [he,←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (hM g n (by omega) (by omega) hx x hbox root hr) (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- All leading original root candidates are summed with their original
source amplitudes and actual cap values. The error bound is derived from
the same uniform coefficient theorem, with no omitted genus/cusp label or
unproved decorated carrier/FN identification. -/
theorem actual_leading_kernel_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a b →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
      |WP.V5.Stage1.RootedLeading.leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n-
        ∑ root∈leadingCandidates S U h, sourceAmplitude P G S U h d root g n x*
          capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
            (primitiveSaddleX g n)|≤ε*∑ root∈leadingCandidates S U h, |sourceAmplitude P G S U h d root g n x| := by
  obtain ⟨M,hM⟩ := actual_candidate_kernel_uniform P G S hS U hc h d hRoot hCover a b ha hb L0 hL0 ε hε
  refine ⟨M+2,?_⟩
  intro g n hg hn hx x hbox
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  rw [leading_kernel_candidate_sum P G S hS U hU h d hCover g n (by omega) x,Finset.sum_div,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ root∈leadingCandidates S U h,
        |rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n-
          sourceAmplitude P G S U h d root g n x*
            capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
              (primitiveSaddleX g n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ root∈leadingCandidates S U h, ε*|sourceAmplitude P G S U h d root g n x| :=
      Finset.sum_le_sum (fun root hr => hM g n (by omega) (by omega) hx x hbox root hr)
    _ = _ := by rw [Finset.mul_sum]

end WP.V5.Stage1.LeadingCompact
