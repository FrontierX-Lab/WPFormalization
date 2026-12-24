import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRemovable

/-! A biholomorphism of the once-punctured surfaces extends over both omitted points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) ∞ M]

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) ∞ N]

open WP.Topology

theorem puncture_extension [CompactSpace M] [CompactSpace N]
    (p : M) (q : N) (e : punctured p ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ punctured q) :
    ∃ E : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ N, E p = q ∧ ∀ x : punctured p, E x = e x := by
  have hA := connectedPunctureBasis_of_complex_charts (finite_singleton p)
    (fun x _ => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
  have hB := connectedPunctureBasis_of_complex_charts (finite_singleton q)
    (fun x _ => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
  obtain ⟨F, hF, he⟩ := homeomorph_extending_finite_punctures
    (finite_singleton p) (finite_singleton q) hA hB e.toHomeomorph
  have h₁ : (fun x : punctured p => F x) = Subtype.val ∘ e := funext hF
  have h₂ : (fun x : punctured q => F.symm x) = Subtype.val ∘ e.symm := by
    funext x
    apply F.injective
    rw [F.apply_symm_apply, Function.comp_apply]
    exact (congrArg Subtype.val (e.apply_symm_apply x).symm).trans (hF (e.symm x)).symm
  have hd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := by
    apply removable p F F.continuous
    rw [h₁]
    exact contMDiff_subtype_val.comp e.contMDiff
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm := by
    apply removable q F.symm F.symm.continuous
    rw [h₂]
    exact contMDiff_subtype_val.comp e.symm.contMDiff
  refine ⟨⟨F.toEquiv, hd, hk⟩, ?_, hF⟩
  exact Set.singleton_injective (by rwa [image_singleton] at he)

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
