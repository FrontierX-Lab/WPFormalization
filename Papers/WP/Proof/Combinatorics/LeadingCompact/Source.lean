import Papers.WP.Proof.Combinatorics.LeadingCompact.Uniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingCompact
open Set Filter WP.External WP.Critical WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.MovingRoot
variable {r q : ℕ}

/-- The exact source leading amplitude n^c*x^(a0-c)*P^(-r), original
inherited factorials, original distinguished volumes and parent root
profile. Ordered roots are not divided by c! or by two. -/
def sourceAmplitude (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (root : Fin q) (g n : ℕ) (x : Fin r → ℝ) : ℝ :=
  ((n : ℝ)^(S.degree root)*primitiveSaddleX g n^(((∑ i∈U, d i) : ℤ)-(S.degree root : ℤ))*
    (2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
    rootVolumeProduct P G S U h d x*parentBoundaryProduct g n (physicalLengths S x root)

theorem candidate_actual_euler (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h) (g : ℕ) (hg : 1≤g) :
    (∀ i∈U, parentGenus root g i=h i) ∧ (∑ i, parentGenus root g i)+r+1=g+q := by
  apply (completeGenusFamily_exact S hS U h g _).mp
  have he := leading_genus_family_eq_image S hS U hU h hCover g hg
  have hm : parentGenus root g∈(leadingCandidates S U h).image (fun root => parentGenus root g) :=
    Finset.mem_image.mpr ⟨root,hr,rfl⟩
  rw [←he] at hm
  exact (Finset.mem_filter.mp hm).1

/-- TRUE same-G finite actual labelled-cusp kernel equals the literal
source amplitude times its support-aware normalized coefficient. The
Euler and selected genus equalities are DERIVED from the original candidate. -/
theorem actual_candidate_kernel_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h)
    (g n : ℕ) (hg : 1≤g) (hn : 2≤n) (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n=
      sourceAmplitude P G S U h d root g n x*
        candidateNormalized P G S U root g n (∑ i∈U, d i) x := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := candidate_root_degree S hS U hU h hCover root hr
  have hc1 : 1≤S.degree root := by omega
  have hdata := candidate_actual_euler S hS U hU h hCover root hr g hg
  by_cases hs : (∑ i∈U, d i)≤n
  · have hstable : Stable g n := by unfold Stable;omega
    have hrt : ∀ i∈U, Stable (parentGenus root g i) (S.degree i+d i) := by
      intro i hi
      rw [hdata.1 i hi]
      exact hRoot i hi
    have he := WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S (parentGenus root g) d U
      g n (by omega) hstable hrt hdata.2 hs x hx
    have hv : (∏ i∈U, wpVolume G (parentGenus root g i) (S.degree i+d i)
        (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
          (2*Real.pi^2)^(dimension (parentGenus root g i) (S.degree i+d i)))=
        rootVolumeProduct P G S U h d x := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hdata.1 i hi]
    rw [hv] at he
    change rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n=_ at he
    rw [he]
    have hxne := (general_planar_saddle_mem g n hg hn).1.ne'
    have hnne : (n : ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have hprofile : parentBoundaryProduct g n (physicalLengths S x root)≠0 :=
      (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _)).ne'
    have hp : (n : ℝ)^(S.degree root)=(n : ℝ)*(n : ℝ)^(S.degree root-1) := by
      rw [←pow_succ',Nat.sub_add_cancel hc1]
    unfold sourceAmplitude candidateNormalized candidateSeries
    rw [ite_eq_left hs,hp]
    push_cast
    field_simp [hxne,hnne,hprofile]
  · rw [rootCuspKernel_overflow P G S U d (parentGenus root g) n hs x,zero_div]
    unfold candidateNormalized
    rw [ite_eq_right hs,zero_div,mul_zero]

/-- Actual complete leading labelled-cusp sum has its literal finite source
amplitude/coefficient decomposition. This is a scalar cut-volume identity,
not decorated carrier integration or an unproved finite-action quotient. -/
theorem actual_leading_kernel_source_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (g n : ℕ) (hg : 1≤g) (hn : 2≤n) (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    WP.V5.Stage1.RootedLeading.leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n=
      ∑ root∈leadingCandidates S U h, sourceAmplitude P G S U h d root g n x*
        candidateNormalized P G S U root g n (∑ i∈U, d i) x := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  rw [leading_kernel_candidate_sum P G S hS U hU h d hCover g n hg x,Finset.sum_div]
  exact Finset.sum_congr rfl (fun root hr => actual_candidate_kernel_factor P G S hS U hc h d hRoot hCover root hr g n hg hn x hx)

end WP.V5.Stage1.LeadingCompact
