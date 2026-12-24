import Papers.WP.Proof.Combinatorics.RootedNonleading.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedNonleading
open Set WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses

/-- Complete TRUE actual original nonleading root-constrained class sum is O(g^(c-1)),
across ALL exterior genera and cusp labels. Constants precede g,n and the
entire original edge box. The class=joint-kernel dictionary is proved from
actual cut realization/classification, not assumed or chosen arbitrarily. -/
theorem actual_nonleading_classes_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∃ g0 : ℕ, ∀ (g n : ℕ),
      g0≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      0≤(∑ o∈nonleadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n ∧
      (∑ o∈nonleadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
        C*(g : ℝ)^((U.card : ℤ)-1) := by
  obtain ⟨C,M,hC,hM,g0,ht⟩ := actual_nonleading_kernel_bound P G S hS U hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,max g0 (2*genusDeficit r q U h+(Finset.univ\U).card+16),?_⟩
  intro g n hg ha0 hsize hng hsaddle x hx
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  rw [actual_nonleading_class_sum_eq_kernel T S hS U hU h ((le_max_right _ _).trans hg) d x (fun f => (hx f).1)]
  exact ht g n ((le_max_left _ _).trans hg) ha0 hsize hng hsaddle x hx

end WP.V5.Stage1.RootedNonleading
