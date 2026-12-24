import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeTerm
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities

/-! Splitting the angular variables and keeping track of the selected input tree. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

abbrev forestInput (s : Shape) := LeafNodeIndex s → FiniteTree

abbrev inputLaw (s : Shape) : Measure (forestInput s) :=
  Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2))

instance inputLaw_probability (s : Shape) : IsProbabilityMeasure (inputLaw s) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  unfold inputLaw
  infer_instance

def markedCell (S : ClassicalSpineSource FixedCutProduct.halfType) (s : Shape)
    (A : Trajectory → ℝ≥0∞) (i : LeafNodeIndex s) (x : Coordinates s) : ℝ≥0∞ :=
  ∫⁻ f, ∫⁻ v, A (assemble s x i f v.val) ∂S.probability ∂inputLaw s

theorem measurable_markedCell (S : ClassicalSpineSource FixedCutProduct.halfType) (s : Shape)
    (A : Trajectory → ℝ≥0∞) (hA : Measurable A) (i : LeafNodeIndex s) :
    Measurable (markedCell S s A i) := by
  unfold markedCell
  apply Measurable.lintegral_prod_right
  apply Measurable.lintegral_prod_right
  exact hA.comp ((measurable_assemble s i).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_subtype_coe.comp measurable_snd))))

theorem marked_split_integral {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) (l r : Shape)
    {ι : Type} [Fintype ι] (G : ι → Coordinates (.node () l r) → ℝ≥0∞)
    (hG : ∀ i, Measurable (G i)) :
    (∑ i, ∫⁻ p, G i p ∂chamber true θ (.node () l r)) =
      ∫⁻ z in sector θ (Real.pi / 2), ∑ i, ∫⁻ x, ∫⁻ y,
        G i ((WP.V5.BC.splitBranch l r).symm (z,x,y))
          ∂chamber true z.2 r ∂chamber true z.1 l := by
  rw [← lintegral_finsetSum Finset.univ (fun i _ => hG i),
    split_integral (red := true) hθ l r _ (Finset.measurable_fun_sum _ (fun i _ => hG i))]
  apply lintegral_congr
  intro z
  have hm (i : ι) : Measurable (fun p : Coordinates l × Coordinates r =>
      G i ((WP.V5.BC.splitBranch l r).symm (z,p))) :=
    (hG i).comp ((WP.V5.BC.splitBranch l r).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  refine Eq.trans ?_ (lintegral_finsetSum Finset.univ
    (fun i _ => (hm i).lintegral_prod_right (ν := chamber true z.2 r)))
  apply lintegral_congr
  intro x
  exact lintegral_finsetSum Finset.univ (fun i _ => (hm i).comp
    (measurable_const.prodMk measurable_id))

theorem inputLaw_split (l r : Shape) (G : forestInput (.node () l r) → ℝ≥0∞)
    (hG : Measurable G) :
    (∫⁻ f, G f ∂inputLaw (.node () l r)) =
      ∫⁻ f, ∫⁻ g, G (Sum.elim f g) ∂inputLaw r ∂inputLaw l := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  have mp := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : LeafNodeIndex l ⊕ LeafNodeIndex r => criticalTreeMeasure (Real.pi / 2))
  exact (mp.lintegral_comp hG).symm.trans
    (lintegral_prod _ (hG.comp mp.measurable).aemeasurable)

end WP.V5.Brownian.BC.P0AuthorRebase
