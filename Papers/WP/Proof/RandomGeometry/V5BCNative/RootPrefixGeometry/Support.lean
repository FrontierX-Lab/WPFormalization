import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.GoodPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.FiniteSupport

/-! Actual finite angular-cell support, under the original conditioned
finite-forest law. This is proved from literal root-cell restriction and
ordinary critical child laws, not placed into a paper source field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open MeasureTheory Set Common VertexRoot StarFactor StarPrefixCarrier StarPrefixCutoff
open QInfiniteRealization SourceConstruction CyclicReroot
open WP.V5.Brownian.BC.Geometry

lemma actual_finiteSeed_support_iff (d : InfiniteStarSeed) (t : FiniteTree) :
    ForestCellSupport (finiteSeed d t) ↔ BlobPatchCell d.1 d.2.1.1 ∧
      StrictAdmissible (Real.pi/2) t.1 t.2 ∧
      ∀ j : OtherPort d.1 d.2.2.1,
        StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2 := by
  classical
  constructor
  · intro hd
    refine ⟨hd.1,?_,?_⟩
    · have he : (finiteSeed d t).2.2 d.2.2.1=t := dite_eq_left rfl
      have hh := hd.2 d.2.2.1
      rw [he] at hh
      exact hh
    · intro j
      have he : (finiteSeed d t).2.2 j.val=d.2.2.2.1 j := dite_eq_right j.property
      have hh := hd.2 j.val
      rw [he] at hh
      exact hh
  · rintro ⟨hb,ht,ho⟩
    exact ⟨hb,actual_finiteSeed_children_strict d t ht ho⟩

lemma actual_tipForestLaw_ae_support_size (n : ℕ) :
    ∀ᵐ p ∂SelectedChildTipExtension.tipForestLaw n,
      ForestCellSupport p.1 ∧ forestLeafCount p.1=n := by
  have he := SelectedChildTipExtension.actual_tipForestLaw_first n
  have ha : ∀ᵐ f ∂(SelectedChildTipExtension.tipForestLaw n).map Prod.fst,
      ForestCellSupport f ∧ forestLeafCount f=n := by
    rw [he]
    exact (actual_finiteConditionedForestLaw_ae_support n).and
      (actual_finiteConditionedForestLaw_ae_size n)
  exact ae_of_ae_map measurable_fst.aemeasurable ha

end WP.V5.Brownian.BC.RootPrefixGeometry
