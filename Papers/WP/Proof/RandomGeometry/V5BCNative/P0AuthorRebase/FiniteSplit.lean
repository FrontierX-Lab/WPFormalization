import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FinitePair

/-! Drop only the boundary line when separating the two angular regions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

theorem finite_split {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ v, A v ∂finiteLaw (Real.pi / 2)) +
    (∫⁻ z in sector θ (Real.pi / 2), ∫⁻ a, ∫⁻ b, A (joinTrees z a b)
      ∂finiteLaw z.2 ∂finiteLaw z.1) ≤ ∫⁻ v, A v ∂finiteLaw θ := by
  classical
  let s := sector θ (Real.pi / 2)
  let t := sector (Real.pi / 2) Real.pi
  let f := fun (p : Shape × Shape) (z : Angle) =>
    unitTerm z.1 p.1 (fun a => unitTerm z.2 p.2 (fun b => A (joinTrees z a b)))
  let g : Shape → ℝ≥0∞
    | .nil => 0
    | .node () l r => ∫⁻ z in s, f (l,r) z
  have h : (∫⁻ z in s, ∫⁻ a, ∫⁻ b, A (joinTrees z a b)
      ∂finiteLaw z.2 ∂finiteLaw z.1) ≤ ∑' u, g u := by
    have hi : Injective (fun p : Shape × Shape => BinaryTree.node () p.1 p.2) := by
      rintro ⟨l,r⟩ ⟨l',r'⟩ he
      simp only [BinaryTree.node.injEq, true_and] at he
      exact Prod.ext he.1 he.2
    refine le_trans (b := ∑' p, ∫⁻ z in s, f p z) ?_
      (ENNReal.tsum_comp_le_tsum_of_injective hi g)
    rw [← lintegral_tsum (f := f) (fun p => (measurable_joinTerm p.1 p.2 A hA).aemeasurable)]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (sector_open θ (Real.pi / 2)).measurableSet] with z hz
    exact expand_pair hz A hA
  have ht : Real.pi / 2 ∈ Ico 0 Real.pi :=
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hx : θ ∈ Ico 0 Real.pi := ⟨hθ.1,hθ.2.trans ht.2⟩
  rw [integrate_finiteLaw (Ico_subset_Icc_self ht) A hA,
    integrate_finiteLaw (Ico_subset_Icc_self hx) A hA]
  refine le_trans (add_le_add le_rfl h) ?_
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro u
  cases u with
  | nil =>
    have he : domain false θ .nil = domain false (Real.pi / 2) .nil := by
      ext x
      exact iff_of_true (show StrictAdmissible θ .nil x from hx)
        (show StrictAdmissible (Real.pi / 2) .nil x from ht)
    simp only [g, add_zero, unitTerm, chamber, he, le_refl]
  | node _ l r =>
    rw [unitTerm_node ht l r A hA,unitTerm_node hx l r A hA]
    have hd : Disjoint t s := by
      refine Set.disjoint_left.mpr fun z hz hw => ?_
      exact (lt_asymm hz.2.2.1 hw.2.2.2)
    have hs : t ∪ s ⊆ sector θ Real.pi := by
      rintro z (⟨ha,hb,h₁,h₂⟩|⟨ha,hb,h₁,h₂⟩)
      · exact ⟨ha,hb,hθ.2.trans h₁,h₂⟩
      · exact ⟨ha,hb,h₁,h₂.trans ht.2⟩
    have hu := lintegral_mono_set (μ := volume) (f := f (l,r)) hs
    rw [Measure.restrict_union hd (sector_open θ (Real.pi / 2)).measurableSet,
      lintegral_add_measure] at hu
    exact hu

end WP.V5.Brownian.BC.P0AuthorRebase
