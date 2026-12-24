import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleAffineSchemeMarkedConormal
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleCommonAffineMarkedRestriction
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange

/-! The genuine marked conormal is preserved by an actual étale map over
its whole affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem pulledBeta_isIso_congr {Y Y' E E' : Scheme.{0}}
    (s : Y ⟶ E) (t : Y' ⟶ E') {f f' : E' ⟶ E} {g g' : Y' ⟶ Y}
    (hf : f = f') (hg : g = g') (h : t ≫ f = g ≫ s) (h' : t ≫ f' = g' ≫ s) :
    IsIso ((Scheme.Modules.pullback t).map (beta s t f g h)) ↔
      IsIso ((Scheme.Modules.pullback t).map (beta s t f' g' h')) := by
  subst f'
  subst g'
  rfl

variable {B X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (p : X ⟶ B) (q : Y ⟶ B) (s : B ⟶ X) (t : B ⟶ Y) (f : Y ⟶ X)
    [IsClosedImmersion s] [IsClosedImmersion t]
    (hp : s ≫ p = 𝟙 B) (hq : t ≫ q = 𝟙 B) (h : t ≫ f = s)

include hp hq in
private theorem actualEtaleMarkedConormal_onAffineRestriction {x : B}
    (D : ActualEtaleCommonAffineMarkedRestriction p q s t f x) :
    IsIso ((Scheme.Modules.pullback D.ground).map
      (conormalMap s t f (𝟙 _) (h.trans (Category.id_comp _).symm))) := by
  let v := D.ground
  let a := D.old
  let b := D.new
  let η := D.oldMark
  let τ := D.newMark
  let j := D.comparison
  let : IsOpenImmersion v := D.groundOpen
  let : IsOpenImmersion a := D.oldOpen
  let : IsOpenImmersion b := D.newOpen
  let : Etale j := D.comparisonEtale
  let : IsLocallyNoetherian (Spec D.C) := isLocallyNoetherian_of_isOpenImmersion b
  let : IsNoetherianRing D.C := isLocallyNoetherian_Spec.mp inferInstance
  have hs : η ≫ a = v ≫ s := D.old_mark
  have ht : τ ≫ b = v ≫ t := D.new_mark
  have he : τ ≫ j = 𝟙 _ ≫ η := D.comparison_mark.trans (Category.id_comp _).symm
  let h₀ : t ≫ f = 𝟙 _ ≫ s := h.trans (Category.id_comp _).symm
  have hOldCart : IsPullback η v a s := sectionChart_isPullback p s hp D.oldGround η D.old_section
    v a D.old_over hs
  have hNewCart : IsPullback τ v b t := sectionChart_isPullback q t hq D.newGround τ D.new_section
    v b D.new_over ht
  let : IsClosedImmersion η := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    hOldCart.flip inferInstance
  let : IsClosedImmersion τ := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    hNewCart.flip inferInstance
  let βs := beta s η a v hs
  let βt := beta t τ b v ht
  let βj := beta η τ j (𝟙 _) he
  let β := beta s t f (𝟙 _) h₀
  let : IsIso βs := openBeta_isIso _ _ _ _ hs hOldCart
  let : IsIso βt := openBeta_isIso _ _ _ _ ht hNewCart
  have hAff := actualEtaleAffineSchemeMarkedConormal_map_isIso D.oldGround D.newGround η τ j
    D.old_section D.new_section D.comparison_over D.comparison_mark
  change IsIso (conormalMap η τ j (𝟙 _) he) at hAff
  have hAffBeta : IsIso ((Scheme.Modules.pullback τ).map βj) := by
    unfold conormalMap at hAff
    simpa only [isIso_comp_left_iff] using hAff
  have hcomp : IsIso ((Scheme.Modules.pullback τ).map
      (beta s τ (j ≫ a) (𝟙 _ ≫ v) (compositeSquare s η τ a v hs j (𝟙 _) he))) := by
    rw [← beta_comp s η τ a v hs j (𝟙 _) he]
    change IsIso ((Scheme.Modules.pullback τ).map
      ((Scheme.Modules.pullbackComp j a).inv.app (ideal s) ≫
        (Scheme.Modules.pullback j).map βs ≫ βj))
    simp only [Functor.map_comp, isIso_comp_left_iff]
    exact hAffBeta
  have hGround : (𝟙 _ ≫ v) = (v ≫ 𝟙 _) := (Category.id_comp _).trans (Category.comp_id _).symm
  have h' := (pulledBeta_isIso_congr s τ D.comparison_total hGround _
    (compositeSquare s t τ f (𝟙 _) h₀ b v ht)).mp hcomp
  rw [← beta_comp s t τ f (𝟙 _) h₀ b v ht] at h'
  change IsIso ((Scheme.Modules.pullback τ).map
    ((Scheme.Modules.pullbackComp b f).inv.app (ideal s) ≫
      (Scheme.Modules.pullback b).map β ≫ βt)) at h'
  simp only [Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] at h'
  have hcomp' := (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp τ b) β).mp h'
  have hbase := (NatIso.isIso_map_iff (Scheme.Modules.pullbackCongr ht) β).mp hcomp'
  have hβ := (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp v t) β).mpr hbase
  change IsIso ((Scheme.Modules.pullback v).map (conormalMap s t f (𝟙 _) h₀))
  unfold conormalMap
  simp only [Functor.map_comp, isIso_comp_left_iff]
  exact hβ

include hp hq in
/-- The original canonical comparison is an isomorphism on the entire
affine marked base, with the actual étale maps of the total schemes. -/
theorem actualEtaleMarkedConormal_map_isIso [IsAffine B] [Etale f] (hf : f ≫ p = q) :
    IsIso (conormalMap s t f (𝟙 _) (h.trans (Category.id_comp _).symm)) := by
  classical
  let D (x : B) := (actualEtaleCommonAffineMarkedRestriction_exists p q s t f hp hq hf h x).some
  let U (x : B) : B.Opens := by
    let : IsOpenImmersion (D x).ground := (D x).groundOpen
    exact (D x).ground.opensRange
  have hcover : iSup U = ⊤ := by
    apply top_unique
    intro x _
    apply Opens.mem_iSup.mpr
    refine ⟨x, ?_⟩
    change x ∈ Set.range (D x).ground
    exact ⟨(D x).point, (D x).point_eq⟩
  let φ := conormalMap s t f (𝟙 _) (h.trans (Category.id_comp _).symm)
  apply isIso_of_scheme_restrictions φ U hcover
  intro x
  let v := (D x).ground
  let : IsOpenImmersion v := (D x).groundOpen
  let e : (U x).toScheme ≅ Spec (D x).R :=
    IsOpenImmersion.isoOfRangeEq (U x).ι v (Scheme.Opens.range_ι _)
  have he : e.hom ≫ v = (U x).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let : IsIso ((Scheme.Modules.pullback v).map φ) :=
    actualEtaleMarkedConormal_onAffineRestriction p q s t f hp hq h (D x)
  have hi : IsIso ((Scheme.Modules.pullback e.hom).map ((Scheme.Modules.pullback v).map φ)) := inferInstance
  have hj := (NatIso.isIso_map_iff
    (Scheme.Modules.pullbackComp e.hom v ≪≫ Scheme.Modules.pullbackCongr he) φ).mp hi
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (U x).ι) φ).mpr hj

end WP.AlgebraicGeometry.MarkedCurves
