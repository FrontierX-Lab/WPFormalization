import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalAffineDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveSmoothSectionCriterion

/-! Lifting over the part unchanged by stabilization. Only affine tests
with a noninvertible contraction remain for the universal-curve assertion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) (X Z : markedOverCurve h Y)

private abbrev p (Y : M g 0) := Y.family.prestable.projection
private abbrev sec := (retainPoint h).obj X.left
private abbrev c := (forgetContraction h).app X.left

/-- The retained test recovers the map of bases to the fixed family. -/
theorem retainedTest_over : retainedTest h Y X ≫ p Y = X.hom.baseMap := by
  have he : (forgetImage h).app X.left ≫ p ((forgetPoint h).obj X.left) = 𝟙 X.left.base :=
    forgetImage_section h X.left
  have hq : X.hom.totalMap ≫ p Y = p ((forgetPoint h).obj X.left) ≫ X.hom.baseMap :=
    X.hom.square.w
  rw [retainedTest, Category.assoc, hq, ← Category.assoc, he]
  exact Category.id_comp _

/-- Even before lifting to a marked curve, every test map gives a genuine
Cartesian comparison of the stabilized families preserving the section. -/
theorem retainedTest_comparison (u : X.left.base ⟶ Z.left.base)
    (hu : u ≫ retainedTest h Y Z = retainedTest h Y X) :
    ∃ a : sec h Y X ⟶ sec h Y Z, a.val.baseMap = u ∧ a.val ≫ Z.hom = X.hom := by
  have hb : u ≫ Z.hom.baseMap = X.hom.baseMap := by
    rw [← retainedTest_over h Y Z, ← Category.assoc, hu, retainedTest_over]
  obtain ⟨a, ⟨ha, he⟩, _⟩ := lift_unique X.hom Z.hom u hb
  have hm : (sec h Y X).point ≫ a.totalMap = a.baseMap ≫ (sec h Y Z).point := by
    apply Z.hom.square.hom_ext
    · have h' : a.totalMap ≫ Z.hom.totalMap = X.hom.totalMap := congrArg Arrow.totalMap he
      rw [Category.assoc, h', Category.assoc, ha]
      exact hu.symm
    · have hq : a.totalMap ≫ p ((forgetPoint h).obj Z.left) =
          p ((forgetPoint h).obj X.left) ≫ a.baseMap := a.square.w
      have hm' (W : markedOverCurve h Y) : (sec h Y W).point ≫
          p ((forgetPoint h).obj W.left) = 𝟙 W.left.base := forgetImage_section h W.left
      change ((sec h Y X).point ≫ a.totalMap) ≫ p ((forgetPoint h).obj Z.left) =
        (a.baseMap ≫ (sec h Y Z).point) ≫ p ((forgetPoint h).obj Z.left)
      rw [Category.assoc, hq, ← Category.assoc, hm', Category.assoc, hm']
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact ⟨⟨a, hm⟩, ha, he⟩

private theorem smooth_transport {F G : StableCurveWithSection U g}
    (a : F ⟶ G) [IsIso a.val.baseMap]
    (H : SmoothSectionNeighbourhood F.family.family.prestable.projection F.point) :
    Nonempty (SmoothSectionNeighbourhood G.family.family.prestable.projection G.point) := by
  let _ : IsIso a.val.totalMap := a.val.square.isIso_fst_of_isIso inferInstance
  let _ : IsOpenImmersion H.j := H.open_j
  let _ : Smooth (H.j ≫ F.family.family.prestable.projection) := H.smooth
  refine ⟨{ U := H.U
            j := H.j ≫ a.val.totalMap
            open_j := inferInstance
            sectionLift := inv a.val.baseMap ≫ H.sectionLift
            factor := ?_
            smooth := ?_ }⟩
  · rw [Category.assoc, ← Category.assoc H.sectionLift, H.factor, a.property,
      IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, a.val.square.w, ← Category.assoc]
    infer_instance

/-- Two presentations of the same point over isomorphic bases are related
by a Cartesian arrow as soon as the source contraction is invertible. -/
theorem universalPoint_lift_iso_test (hc : IsIso (c h Y X)) (u : X.left.base ⟶ Z.left.base)
    [IsIso u] (hu : u ≫ retainedTest h Y Z = retainedTest h Y X) :
    ∃ b : X ⟶ Z, b.left.baseMap = u := by
  obtain ⟨a, ha, he⟩ := retainedTest_comparison h Y X Z u hu
  let _ : IsIso a.val.baseMap := by rw [ha]; infer_instance
  obtain ⟨H⟩ := (retainPoint_smooth_iff_isIso h X.left).mpr hc
  obtain ⟨H'⟩ := smooth_transport a H
  obtain ⟨b, hb⟩ := (retainPoint_bijective_on_smooth h X.left Z.left H H').surjective a
  have he' : (forgetPoint h).map b = a.val := congrArg Subtype.val hb
  refine ⟨CostructuredArrow.homMk b (by rw [he', he]), ?_⟩
  exact (congrArg Arrow.baseMap he').trans ha

/-- Every test arrow from the unchanged part lifts to the genuine marked
families, even if the target has exceptional components elsewhere. -/
theorem universalPoint_lift_unchanged (hc : IsIso (c h Y X)) (u : X.left.base ⟶ Z.left.base)
    (hu : u ≫ retainedTest h Y Z = retainedTest h Y X) :
    ∃ b : X ⟶ Z, b.left.baseMap = u := by
  let W := restrictMarkedOverCurve h Y Z u
  let k := restrictMarkedOverCurveMap h Y Z u
  have hw : 𝟙 X.left.base ≫ retainedTest h Y W = retainedTest h Y X :=
    (Category.id_comp _).trans ((retainedTest_naturality h Y k).symm.trans hu)
  obtain ⟨b, hb⟩ := universalPoint_lift_iso_test h Y X W hc _ hw
  refine ⟨b ≫ k, ?_⟩
  change b.left.baseMap ≫ k.left.baseMap = _
  rw [hb]
  exact Category.id_comp _

variable [Y.base.IsSeparated]

/-- In particular the diagonal expansion image contains the entire
unchanged locus, including over nonreduced test schemes. -/
theorem diagonalExpansionImage_of_isIso (hc : IsIso (c h Y X)) :
    diagonalExpansionImage h Y X := by
  have hu : retainedTest h Y X ≫ retainedTest h Y (diagonalExpansion h Y) =
      retainedTest h Y X := by
    rw [diagonalExpansion_test]
    exact Category.comp_id _
  obtain ⟨b, _⟩ := universalPoint_lift_unchanged h Y X _ hc _ hu
  exact ⟨b⟩

/-- Only affine tests on which the contraction changes the marked family
must be treated to prove the full equivalence. -/
theorem universalPointFunctor_isEquivalence_iff_affine_exceptional :
    (universalPointFunctor h Y).IsEquivalence ↔
      ∀ W : markedOverCurve h Y, IsAffine W.left.base →
        ¬IsIso ((forgetContraction h).app W.left) → Nonempty (W ⟶ diagonalExpansion h Y) := by
  rw [universalPointFunctor_isEquivalence_iff_affine]
  refine ⟨fun H W hW _ => H W hW, ?_⟩
  intro H W hW
  by_cases hc : IsIso ((forgetContraction h).app W.left)
  · exact diagonalExpansionImage_of_isIso h Y W hc
  · exact H W hW hc

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
