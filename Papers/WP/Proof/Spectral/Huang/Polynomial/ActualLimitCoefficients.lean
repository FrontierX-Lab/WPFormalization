import Papers.WP.Proof.Spectral.Huang.OrbitalLimit
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalCoefficientLinear
import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External WP.HigherOrder Filter Finset
attribute [local instance] Classical.propDecidable

/-- Every genuine original expansion identifies the same literal limit family
on admissible tests. This proves the source-canonical meaning of the definition. -/
theorem actualLimitCoefficients_eq_of_original {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C n : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (j : ℕ) (hj : 1 ≤ j) (f : HuangTestSpace) :
    actualLimitCoefficients G H j n f = κ j n f := by
  unfold actualLimitCoefficients
  rw [actualFunctionCutoff_on_space]
  change inverseLimitCoefficient (fun i => shiftedOrbitalLinear G H A n i f)
    (fun i => ((i+3:ℕ):ℝ)) j = _
  rw [inverseLimitCoefficient_eq_of_expansion _ _ _ shifted_genus_tendsto
    (original_expansion_to_inverse G H A κ C n h f)]
  exact ite_eq_right (by omega)

/-- The original-scope classical expansion is transported to the independently
defined actual limit family. Its additive threshold is unchanged. -/
theorem actualLimitCoefficients_original_expansion {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) :
    OriginalOrbitalExpansion G H (actualLimitCoefficients G H) (originalExpansionConstant G H A) := by
  intro g n R f T B hg hf hdom
  have hh := (originalExpansionConstant_spec G H A).2 g n R f T B hg hf hdom
  have he : ∀j∈Icc 1 R,actualLimitCoefficients G H j n f=originalCoefficients G H A j n f := by
    intro j hj
    exact actualLimitCoefficients_eq_of_original G H A _ _ n
      (originalExpansionConstant_spec G H A).2 j (mem_Icc.mp hj).1 (ofHuangTest f T B hf)
  unfold huangOrbitalRemainder at hh ⊢
  convert hh using 2
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [he j hj]

end WP.V5.Spectral.CriticalCountProof
