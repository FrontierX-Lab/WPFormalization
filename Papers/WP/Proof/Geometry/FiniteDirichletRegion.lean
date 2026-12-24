import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- Finitely many unchanged original orbit-distance comparisons. -/
def finiteDirichletRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) : Set ℍ :=
  {z | ∀ a ∈ F, dist z o ≤ dist z (a • o)}

theorem dirichletCell_subset_finiteRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    dirichletCell Γ o ⊆ finiteDirichletRegion Γ o F := fun _ hz a _ => hz a

theorem center_mem_finiteRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    o ∈ finiteDirichletRegion Γ o F := by
  intro a _
  simpa only [dist_self] using (dist_nonneg : 0 ≤ dist o (a • o))

theorem isClosed_finiteRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    IsClosed (finiteDirichletRegion Γ o F) := by
  have he : finiteDirichletRegion Γ o F = ⋂ a : F, {z : ℍ | dist z o ≤ dist z ((a : Γ) • o)} := by
    ext z
    simp only [finiteDirichletRegion, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [he]
  exact isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))

theorem klein_image_finiteRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    klein '' finiteDirichletRegion Γ o F = Metric.ball 0 1 ∩
      {w : ℂ | ∀ a ∈ F, kleinDistanceForm o (a • o) w ≤ 0} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z, ?_⟩
    exact fun a ha => (dist_le_iff_klein_halfplane o (a • o) z).mp (hz a ha)
  · rintro ⟨hw, hf⟩
    let z := kleinHomeomorph.symm ⟨w, hw⟩
    have hz : klein z = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)
    refine ⟨z, ?_, hz⟩
    intro a ha
    apply (dist_le_iff_klein_halfplane o (a • o) z).mpr
    simpa only [hz] using hf a ha

theorem convex_klein_finiteRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    Convex ℝ (klein '' finiteDirichletRegion Γ o F) := by
  rw [klein_image_finiteRegion]
  apply (convex_ball (0 : ℂ) 1).inter
  intro v hv w hw a b ha hb hab γ hγ
  exact convex_klein_halfplane o (γ • o) (hv γ hγ) (hw γ hγ) ha hb hab

theorem isPreconnected_finiteRegion (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    IsPreconnected (finiteDirichletRegion Γ o F) := by
  have hk : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  exact hk.isInducing.isPreconnected_image.mp (convex_klein_finiteRegion Γ o F).isPreconnected

end WP.Geometry.HyperbolicDirichlet
