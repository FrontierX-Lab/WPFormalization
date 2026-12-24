import Papers.WP.Proof.Combinatorics.RootedNonleading.Subset

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.RootedNonleading
open Set MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses WP.V5.Stage1.CarrierCut

/-- The actual SAME-G WP expectation of the COMPLETE original nonleading rooted
ordered multicurve window statistic is O(g^(c-1)), uniformly over the physical
box, ALL exterior genera and original cusp labels. It uses the normal scalar
MI and the proved complete class dictionary/analytic profile bounds, without
a target estimate, arbitrary law or decorated-fibre MI as a premise. -/
theorem actual_nonleading_window_expectation_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∃ g0 : ℕ, ∀ (g n : ℕ),
      g0≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (I : Fin r → Set ℝ), (∀ f, MeasurableSet (I f)) → (∀ f, I f⊆Icc (0 : ℝ) L0) →
      (∫⁻ X, subsetStatistic T S U h (nonleadingClassSet T S U h d) (pantsWindowTest I) X ∂wpProbability G g n) ≤
      ENNReal.ofReal (C*(g : ℝ)^((U.card : ℤ)-1)*
        (L0^2/2)^(carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)) := by
  obtain ⟨C,M,hC,hM,g0,ht⟩ := actual_nonleading_classes_window_integral_bound P G H T S hS U hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,max g0 3,?_⟩
  intro g n hg ha0 hsize hng hsaddle I hI hbox
  have hg3 : 3 ≤ g := (le_max_right _ _).trans hg
  have hnpos : 0<((n-1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hnNat : 0<n-1 := by exact_mod_cast hnpos
  have hn : 1 ≤ n := by omega
  exact (actual_subset_probability_integral_le T S U h (nonleadingClassSet T S U h d) MI hg3 hn _ (pantsWindowTest_measurable I hI)).trans
    (ht g n ((le_max_left _ _).trans hg) ha0 hsize hng hsaddle I hbox)

end WP.V5.Stage1.RootedNonleading
