import Papers.WP.Proof.Combinatorics.ProfileAggregate.MixedEdgeCatalogue
import Papers.WP.Proof.Combinatorics.RootedNonleading.Subset

/-! Integrate the actual original marked exterior-edge catalogue using the
same WP measure and one length Jacobian per original edge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Classical ENNReal

universe u v w z

namespace WP.V5.Stage1.ProfileAggregate
open Set MeasureTheory WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedNonleading

/-- Every nonleading marked-waist rooted cut catalogue has actual WP
expected ordered window count O(g). All original edges and endpoint
restrictions are retained, including the marked exterior edge. -/
theorem mixed_nonleading_catalogue_window_mean_linear_bound
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.card = 1) (e : Fin r)
    (hOutside : S.edgeVertex (e,0) ∉ U ∧ S.edgeVertex (e,1) ∉ U)
    (hCover : ∀ f : Fin r, f ≠ e → S.edgeVertex (f,0) ∈ U ∨ S.edgeVertex (f,1) ∈ U)
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, Stable (h i) (S.degree i+d i))
    (L a b N : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (hb : b < xCritical) (hN : 0 < N) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∃ g0 : ℕ, ∀ g n : ℕ,
      g0 ≤ g → (∑ i ∈ U,d i) ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ) ≤ N*(g : ℝ) →
      primitiveSaddleX g n ∈ Icc a b →
      ∀ I : Fin r → Set ℝ, (∀ i, MeasurableSet (I i)) → (∀ i, I i ⊆ Icc 0 L) →
        let J := mixedNonleadingClassSet T S U h d g n
        let count := subsetStatistic T S U h J (pantsWindowTest I)
        Measurable count ∧
          (∫⁻ X, count X ∂wpProbability G g n) ≤ ENNReal.ofReal (C*(g : ℝ)*(L^2/2)^r) := by
  obtain ⟨C,M,hC,hM,g0,hVolume⟩ := mixed_nonleading_class_volume_linear_bound T
    S hS U hU e hOutside hCover h d hRoot L a b N hL ha hb hN
  refine ⟨C,M,hC,hM,max g0 3,?_⟩
  intro g n hg hn hsize hng hSaddle I hI hBox
  let J := mixedNonleadingClassSet T S U h d g n
  have hg₃ := (le_max_right g0 3).trans hg
  have hnR : 0 < ((n-1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hnN : 0 < n-1 := by exact_mod_cast hnR
  have hn₁ : 1 ≤ n := by omega
  have hm := pantsWindowTest_measurable I hI
  refine ⟨subsetStatistic_measurable T S U h J MI _ hm,?_⟩
  refine (actual_subset_probability_integral_le T S U h J MI hg₃ hn₁ _ hm).trans ?_
  apply physical_window_lintegral_le_const _ I L _ hL (mul_nonneg hC.le (Nat.cast_nonneg _)) hBox
  intro x hx
  exact hVolume g n ((le_max_left _ _).trans hg) hn hsize hng hSaddle x hx

end WP.V5.Stage1.ProfileAggregate
