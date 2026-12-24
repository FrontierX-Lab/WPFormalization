import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineGlueFromOpenPullbacks
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenChartPullbackIntersection

/-! Actual module maps on disjoint open subschemes of the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Function
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem homSection_subsingleton_bot (X : Scheme.{0}) (M N : X.Modules) :
    Subsingleton (HomSection X M N (⊥ : X.Opens)) := by
  constructor
  intro a b
  let H : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(homSheaf X M N).presheaf, (homSheaf X M N).isSheaf⟩
  let U : Empty → X.Opens := fun i ↦ nomatch i
  exact H.eq_of_locally_eq' U ⊥ (fun i ↦ nomatch i) bot_le a b (fun i ↦ nomatch i)

set_option maxRecDepth 2450 in
set_option maxHeartbeats 3200000 in
-- Use the original over-site Hom sheaf over the actual images and recover the given pullbacks.
/-- Comparisons on a disjoint cover of actual open subschemes give an
isomorphism on the original scheme recovering each of those comparisons. -/
theorem actualModuleIso_glue_of_disjointOpenImmersions {X : Scheme.{0}} {M N : X.Modules}
    {ι : Type} (Z : ι → Scheme.{0}) (u : ∀ j, Z j ⟶ X) [∀ j, IsOpenImmersion (u j)]
    (hU : iSup (fun j ↦ (u j).opensRange) = ⊤)
    (hD : Pairwise (Disjoint on fun j ↦ (u j).opensRange))
    (a : ∀ j, (Scheme.Modules.pullback (u j)).obj M ≅ (Scheme.Modules.pullback (u j)).obj N) :
    ∃ ψ : M ≅ N, ∀ j, (Scheme.Modules.pullback (u j)).map ψ.hom = (a j).hom := by
  let U := fun j ↦ (u j).opensRange
  let b := fun j ↦ actualOpenChartPullbackIso (u j) (a j)
  let s := fun j ↦ actualOpenPullbackIsoToOver M N (U j) (b j)
  have h (i j : ι) : restrict X M N (inf_le_left : U i ⊓ U j ≤ U i) (s i).hom =
      restrict X M N (inf_le_right : U i ⊓ U j ≤ U j) (s j).hom := by
    by_cases hij : i = j
    · subst j
      rfl
    · have hbot : U i ⊓ U j = ⊥ := disjoint_iff.mp (hD hij)
      letI : Subsingleton (HomSection X M N (U i ⊓ U j)) :=
        hbot.symm ▸ homSection_subsingleton_bot X M N
      exact Subsingleton.elim _ _
  obtain ⟨ψ, hψ⟩ := exists_globalIso X M N U hU s h
  refine ⟨ψ, fun j ↦ ?_⟩
  have he := congrArg (actualHomSectionPullback M N (U j)) (hψ j)
  have h₀ := actualHomSectionPullback_over M N (U j) ψ.hom
  have h₁ := actualHomSectionPullback_openPullbackIsoToOver M N (U j) (b j)
  have hIso := congrArg Iso.hom (actualOpenChartPullbackIso_map (u j) ψ)
  have hr := hIso.trans (h₀.symm.trans (he.trans h₁))
  exact actualOpenChartPullbackIso_hom_injective (u j) hr

end WP.AlgebraicGeometry.MarkedCurves
