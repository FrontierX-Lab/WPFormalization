import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothGenusZeroEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFamilyOpen

/-! The configuration chart has open pullback on every original stable family. -/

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

variable {Y : Over (pullback q p)} (e : (actualStableChartComparison q p G F).obj.RepresentableBy Y)

local notation "l" => Y.hom ≫ pullback.fst q p
local notation "r" => Y.hom ≫ pullback.snd q p

/-- Points of the actual comparison with both maps fixed. -/
def comparisonAt {W : Scheme.{0}} (s : W ⟶ T) (b : W ⟶ S) (h : s ≫ q = b ≫ p)
    (E : (actualStableChartComparison q p G F).obj.RepresentableBy Y) :
    {k : W ⟶ Y.left // k ≫ l = s ∧ k ≫ r = b} ≃
      (cartesianStableFamily G s ⟶ cartesianStableFamily F b) := by
  let P := Over.mk (pullback.lift s b h)
  let d : (P ⟶ Y) ≃ (cartesianStableFamily G s ⟶ cartesianStableFamily F b) :=
    E.homEquiv.trans (actualStableChartPointEquiv q p G F s b h)
  refine Equiv.trans ?_ d
  refine {
    toFun := fun k => Over.homMk k.val ?_
    invFun := fun i => ⟨i.left, ?_, ?_⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  · apply pullback.hom_ext
    · rw [Category.assoc, k.property.1]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, k.property.2]
      exact (pullback.lift_snd _ _ _).symm
  · rw [← Category.assoc, Over.w]
    exact pullback.lift_fst _ _ _
  · rw [← Category.assoc, Over.w]
    exact pullback.lift_snd _ _ _

include e in
/-- Lifting along a classifying chart requires smoothness only after the test map. -/
theorem uniqueLift_of_smooth_after (hc : ClassifiesSmooth p F)
    {W : Scheme.{0}} (s : W ⟶ T) (hs : SmoothOfRelativeDimension 1 (pullback.snd
      G.prestable.projection s)) :
    ∃! k : W ⟶ Y.left, k ≫ l = s := by
  let H := cartesianStableFamily G s
  let : SmoothOfRelativeDimension 1 H.prestable.projection := hs
  obtain ⟨b, hb, z, hu, hsub⟩ := classifyingMap p F (s ≫ q) H hc
  let d := comparisonAt p F q G s b hb.symm e
  let j := d.symm z
  refine ⟨j.val, j.property.1, ?_⟩
  intro k hk
  let c := k ≫ r
  have he : c ≫ p = s ≫ q := by
    rw [← hk]
    simp only [c, Category.assoc, pullback.condition]
  have hcb : c = b := hu c he (comparisonAt p F q G s c he.symm e ⟨k, hk, rfl⟩)
  exact congrArg Subtype.val (d.injective (hsub.elim (d ⟨k, hk, hcb⟩) (d j)))

include e in
/-- The original family becomes smooth after pullback to the comparison itself. -/
theorem comparison_smooth [SmoothOfRelativeDimension 1 F.prestable.projection] :
    SmoothOfRelativeDimension 1 (pullback.snd G.prestable.projection l) := by
  have he : l ≫ q = r ≫ p := by rw [Category.assoc, pullback.condition, Category.assoc]
  let z := comparisonAt p F q G l r he e ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have hz : z.iso.hom ≫ pullback.snd F.prestable.projection r =
      pullback.snd G.prestable.projection l := z.hom_over
  rw [← hz]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) _ _
    (MorphismProperty.pullback_snd _ _ (inferInstanceAs
      (SmoothOfRelativeDimension 1 F.prestable.projection)))

include e in
/-- The represented comparison is an open immersion on every original test family,
with image exactly the locus of smooth fibres. -/
theorem comparison_open [SmoothOfRelativeDimension 1 F.prestable.projection]
    (hc : ClassifiesSmooth p F) :
    IsOpenImmersion l ∧ ∀ (W : Scheme.{0}) (s : W ⟶ T),
      (∃ k : W ⟶ Y.left, k ≫ l = s) ↔
        SmoothOfRelativeDimension 1 (pullback.snd G.prestable.projection s) := by
  let a := G.prestable.projection
  let : IsProper a := G.prestable.proper
  let : Flat a := G.prestable.flat
  let : LocallyOfFinitePresentation a := G.prestable.lfp
  let U := actualSmoothFamilyOpen a 1
  have hl := comparison_smooth p F q G e
  have hh : Set.range (l) ⊆ Set.range U.ι := (actualSmoothFamilyOpen_iff a l 1).mpr hl
  let i := IsOpenImmersion.lift U.ι (l) hh
  have hi : i ≫ U.ι = l := IsOpenImmersion.lift_fac _ _ _
  have hu : SmoothOfRelativeDimension 1 (pullback.snd a U.ι) :=
    (actualSmoothFamilyOpen_iff a U.ι 1).mp Set.Subset.rfl
  obtain ⟨j, hj, _⟩ := uniqueLift_of_smooth_after p F q G e hc U.ι hu
  have hji : j ≫ i = 𝟙 _ := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, hi, hj, Category.id_comp]
  have hij : i ≫ j = 𝟙 _ := by
    apply (uniqueLift_of_smooth_after p F q G e hc l hl).unique
    · rw [Category.assoc, hj, hi]
    · exact Category.id_comp _
  let : IsIso i := ⟨j, hij, hji⟩
  constructor
  · rw [← hi]
    infer_instance
  intro W s
  constructor
  · rintro ⟨k, rfl⟩
    apply (actualSmoothFamilyOpen_iff a _ 1).mp
    exact fun _ ⟨x, hx⟩ => hh ⟨k x, hx⟩
  · exact fun h => (uniqueLift_of_smooth_after p F q G e hc s h).exists

end FreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)

/-- The same single smooth chart is representable étale on the original compactified
stack for all n ≥ 3, including tests with both smooth and nodal fibres. Its image is
precisely the smooth substack. -/
theorem exists_actualStableGenusZeroOpenChart (n : ℕ) (hn : 3 ≤ n) :
    ∃ (S : Scheme.{0}) (p : S ⟶ ground) (F : StableMarkedCurveFamily S 0 n),
      SmoothOfRelativeDimension 1 F.prestable.projection ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ ground) (G : StableMarkedCurveFamily T 0 n),
        ∃ Y : Over (pullback q p),
          Nonempty ((actualStableChartComparison q p G F).obj.RepresentableBy Y) ∧
          IsOpenImmersion (Y.hom ≫ pullback.fst q p) ∧ Etale (Y.hom ≫ pullback.fst q p) ∧
          ∀ (W : Scheme.{0}) (s : W ⟶ T),
            (∃ k : W ⟶ Y.left, k ≫ Y.hom ≫ pullback.fst q p = s) ↔
              SmoothOfRelativeDimension 1 (pullback.snd G.prestable.projection s) := by
  obtain ⟨S, p, F, hF, hc⟩ := FreshMark.exists_genusZero_classifyingFamily hn
  refine ⟨S, p, F, hF, ?_⟩
  intro T q G
  obtain ⟨Y, ⟨e⟩, _⟩ := exists_actualStableChartPullback q p G F (by omega)
  obtain ⟨ho, he⟩ := FreshMark.comparison_open p F q G e hc
  exact ⟨Y, ⟨e⟩, ho, inferInstance, he⟩

end WP.AlgebraicGeometry.MarkedCurves
