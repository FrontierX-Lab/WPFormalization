import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroConfiguration

/-! The smooth genus-zero stack has a representable, surjective, étale chart for all n ≥ 3. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace FreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S T : Scheme.{0}} {g n : ℕ} (p : S ⟶ ground)
    (F : StableMarkedCurveFamily S g n) (q : T ⟶ ground)
    (G : StableMarkedCurveFamily T g n)

/-- The classifier supplies exactly one parameter map and one marked comparison. -/
theorem classifyingMap (hc : ClassifiesSmooth p F)
    [SmoothOfRelativeDimension 1 G.prestable.projection] :
    ∃ (b : T ⟶ S) (_ : b ≫ p = q) (_ : G ⟶ cartesianStableFamily F b),
      (∀ (c : T ⟶ S) (_ : c ≫ p = q) (_ : G ⟶ cartesianStableFamily F c), c = b) ∧
      Subsingleton (G ⟶ cartesianStableFamily F b) := by
  obtain ⟨⟨b, a⟩, ⟨hb, ha, hm⟩, hu⟩ := hc q G inferInstance
  refine ⟨b, hb, toMarkedIso (F := F) (G := G) ha hm, ?_, ?_⟩
  · intro c he z
    have h := ofMarkedIso (F := F) (G := G) (b := c) z
    exact congrArg Prod.fst (hu (c, _) ⟨he, h⟩)
  · constructor
    intro z w
    have hz := ofMarkedIso (F := F) (G := G) (b := b) z
    have hw := ofMarkedIso (F := F) (G := G) (b := b) w
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    have ez := hu (b, z.iso.hom ≫ pullback.fst F.prestable.projection b) ⟨hb, hz⟩
    have ew := hu (b, w.iso.hom ≫ pullback.fst F.prestable.projection b) ⟨hb, hw⟩
    exact pullback.hom_ext (congrArg Prod.snd (ez.trans ew.symm))
      (z.hom_over.trans w.hom_over.symm)

variable {Y : Over (pullback q p)}

private theorem uniqueLift (hc : ClassifiesSmooth p F)
    [SmoothOfRelativeDimension 1 G.prestable.projection]
    (e : (actualStableChartComparison q p G F).obj.RepresentableBy Y)
    {W : Scheme.{0}} (s : W ⟶ T) :
    ∃! k : W ⟶ Y.left, k ≫ Y.hom ≫ pullback.fst q p = s := by
  let H := cartesianStableFamily G s
  let : SmoothOfRelativeDimension 1 H.prestable.projection :=
    MorphismProperty.pullback_snd G.prestable.projection s
      (inferInstanceAs (SmoothOfRelativeDimension 1 G.prestable.projection))
  obtain ⟨b, hb, z, hu, hs⟩ := classifyingMap p F (s ≫ q) H hc
  let P := Over.mk (pullback.lift s b hb.symm)
  let d : (P ⟶ Y) ≃ (H ⟶ cartesianStableFamily F b) := e.homEquiv.trans
    (actualStableChartPointEquiv q p G F s b hb.symm)
  let j := d.symm z
  refine ⟨j.left, ?_, ?_⟩
  · change j.left ≫ Y.hom ≫ pullback.fst q p = s
    rw [← Category.assoc, Over.w]
    exact pullback.lift_fst _ _ _
  intro k hk
  let c := k ≫ Y.hom ≫ pullback.snd q p
  have he : c ≫ p = s ≫ q := by
    rw [← hk]
    simp only [c, Category.assoc, pullback.condition]
  have key : k ≫ Y.hom = pullback.lift s c he.symm := by
    apply pullback.hom_ext
    · rw [Category.assoc, hk, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd]
  let l : Over.mk (pullback.lift s c he.symm) ⟶ Y := Over.homMk k key
  have hcb : c = b := hu c he (actualStableChartPointEquiv q p G F s c he.symm
    (e.homEquiv l))
  have hkp : k ≫ Y.hom = P.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, hk]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc]
      exact hcb.trans (pullback.lift_snd _ _ _).symm
  let i : P ⟶ Y := Over.homMk k hkp
  have hij : i = j := d.injective (hs.elim _ _)
  exact congrArg (fun a : P ⟶ Y => a.left) hij

/-- For a smooth test family the actual represented pullback is isomorphic to the
test scheme. The argument uses all schemes as further tests. -/
theorem pullback_isIso (hc : ClassifiesSmooth p F)
    [SmoothOfRelativeDimension 1 G.prestable.projection]
    (e : (actualStableChartComparison q p G F).obj.RepresentableBy Y) :
    IsIso (Y.hom ≫ pullback.fst q p) := by
  let u := Y.hom ≫ pullback.fst q p
  obtain ⟨j, hj, _⟩ := uniqueLift p F q G hc e (𝟙 T)
  refine ⟨j, ?_, hj⟩
  apply (uniqueLift p F q G hc e u).unique
  · change (u ≫ j) ≫ u = u
    rw [Category.assoc, show j ≫ u = 𝟙 _ from hj, Category.comp_id]
  · exact Category.id_comp _

end FreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)

/-- In genus zero, for every stable number of marks, one genuine smooth family
classifies smooth objects. Every represented comparison over an arbitrary smooth
test family is an isomorphism to its base, hence surjective and étale. -/
theorem exists_actualStableSmoothGenusZeroEtaleAtlas (n : ℕ) (hn : 3 ≤ n) :
    ∃ (S : Scheme.{0}) (p : S ⟶ ground) (F : StableMarkedCurveFamily S 0 n),
      SmoothOfRelativeDimension 1 F.prestable.projection ∧
      FreshMark.ClassifiesSmooth p F ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ ground) (G : StableMarkedCurveFamily T 0 n),
        SmoothOfRelativeDimension 1 G.prestable.projection →
          ∃ Y : Over (pullback q p),
            Nonempty ((actualStableChartComparison q p G F).obj.RepresentableBy Y) ∧
            IsIso (Y.hom ≫ pullback.fst q p) ∧ Etale (Y.hom ≫ pullback.fst q p) ∧
            Surjective (Y.hom ≫ pullback.fst q p) := by
  obtain ⟨S, p, F, hF, hc⟩ := FreshMark.exists_genusZero_classifyingFamily hn
  refine ⟨S, p, F, hF, hc, ?_⟩
  intro T q G hG
  obtain ⟨Y, ⟨e⟩, _⟩ := exists_actualStableChartPullback q p G F (by omega)
  let hi := FreshMark.pullback_isIso p F q G hc e
  exact ⟨Y, ⟨e⟩, hi, inferInstance, inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves
