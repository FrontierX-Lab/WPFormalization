import Papers.WP.Proof.Geometry.Node.ProjectiveBranchNodeChart
import Papers.WP.Proof.Geometry.Node.ProjectiveLineChartCover
import Papers.WP.Proof.Geometry.Node.NodeBranchNormalStalks

/-! Field-valued projective lines and their actual scheme coproduct have
integrally closed domain stalks. No global domain structure on the disjoint
union or branch product is asserted or used. -/
noncomputable section
namespace WP.Geometry.ProjectiveBranchCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection WP.Geometry.ProjectiveBranchCover

private theorem normal_at_image {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)
    (h : IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x)) := by
  let := h.1
  let := h.2
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨MulEquiv.isDomain _ e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩

variable (K : Type*) [Field K]

theorem projectiveLine_stalk_normal (p : projectiveLine K) :
    IsDomain ((projectiveLine K).presheaf.stalk p) ∧
      IsIntegrallyClosed ((projectiveLine K).presheaf.stalk p) := by
  rcases line_affineChart_cover K p with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact normal_at_image (lineChartEmbedding K) q (NodeNormalization.polynomial_stalk_normal K q)
  · let : IsOpenImmersion (alternateChartEmbedding K) := alternateChart_open K
    exact normal_at_image (alternateChartEmbedding K) q
      (NodeNormalization.polynomial_stalk_normal K q)

theorem source_stalk_normal (p : Source K) :
    IsDomain ((Source K).presheaf.stalk p) ∧ IsIntegrallyClosed ((Source K).presheaf.stalk p) := by
  obtain ⟨p | p, rfl⟩ := (coprodMk (projectiveLine K) (projectiveLine K)).surjective p
  · rw [coprodMk_inl]
    exact normal_at_image (coprod.inl : projectiveLine K ⟶ Source K) p
      (projectiveLine_stalk_normal K p)
  · rw [coprodMk_inr]
    exact normal_at_image (coprod.inr : projectiveLine K ⟶ Source K) p
      (projectiveLine_stalk_normal K p)

theorem complexProjectiveLine_stalk_normal (p : projectiveLine ℂ) :
    IsDomain ((projectiveLine ℂ).presheaf.stalk p) ∧
      IsIntegrallyClosed ((projectiveLine ℂ).presheaf.stalk p) := projectiveLine_stalk_normal ℂ p

theorem complexSource_stalk_normal (p : Source ℂ) :
    IsDomain ((Source ℂ).presheaf.stalk p) ∧ IsIntegrallyClosed ((Source ℂ).presheaf.stalk p) :=
  source_stalk_normal ℂ p

end WP.Geometry.ProjectiveBranchCover
