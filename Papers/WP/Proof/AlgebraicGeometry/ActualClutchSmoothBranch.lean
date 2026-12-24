import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionEtaleBase
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre

/-! Smooth branch charts on ambient opens and the unchanged locus of the union. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

theorem smooth_branch (p : X ⟶ k) (a : k ⟶ X) (hp : AtWorstNodal p)
    (ha : SmoothSectionNeighbourhood p a) (i : X ⟶ Z) [IsClosedImmersion i] :
    ∃ U : Z.Opens, (a ≫ i) o ∈ U ∧
      ∀ V : Z.Opens, (V : Set Z) ⊆ (U : Set Z) →
        SmoothOfRelativeDimension 1 (pullback.fst i V.ι ≫ p) := by
  have : IsOpenImmersion ha.j := ha.open_j
  have : Smooth (ha.j ≫ p) := ha.smooth
  have hs : SmoothAt p (a o) := by
    rw [← ha.factor]
    exact actualNodal_smoothOpen_smoothAt p hp ha.j (ha.sectionLift o)
  obtain ⟨W, j, hj, w, hw, hs⟩ := hs
  let : IsOpenImmersion j := hj
  let U : Z.Opens := ⟨(i '' (Set.range j)ᶜ)ᶜ,
    (i.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨t, ht, ht'⟩
    exact ht ⟨w, hw.trans (i.isClosedEmbedding.injective ht').symm⟩
  intro V hV
  let u := pullback.fst i V.ι
  have hu : Set.range u ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    by_contra hn
    have h : i (u t) = V.ι (pullback.snd i V.ι t) :=
      congrArg (fun m => m t) (pullback.condition (f := i) (g := V.ι))
    exact hV (pullback.snd i V.ι t).property ⟨_, hn, h⟩
  let v := IsOpenImmersion.lift j u hu
  have hv : v ≫ j = u := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion v := by
    have : IsOpenImmersion (v ≫ j) := by rw [hv]; infer_instance
    exact IsOpenImmersion.of_comp v j
  change SmoothOfRelativeDimension 1 (u ≫ p)
  rw [← hv, Category.assoc]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) v _ hs

theorem unchanged [IsReduced Z] (r : Z ⟶ k) (i : X ⟶ Z) [IsClosedImmersion i]
    (hi : AtWorstNodal (i ≫ r)) (U : Z.Opens) (hU : (U : Set Z) ⊆ Set.range i)
    (x : Z) (hx : x ∈ U) : SmoothAt r x ∨ Nonempty (NodeNeighbourhood r x) := by
  let f := pullback.fst i U.ι
  let g := pullback.snd i U.ι
  have : Surjective g := by
    constructor
    intro z
    obtain ⟨w, hw⟩ := hU z.property
    obtain ⟨t, _, ht⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback i U.ι) w z hw
    exact ⟨t, ht⟩
  have : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  have hs : AtWorstNodal ((g ≫ U.ι) ≫ r) := by
    rw [← show f ≫ i = g ≫ U.ι from pullback.condition, Category.assoc]
    exact atWorstNodal_openImmersion _ f hi
  obtain ⟨t, ht⟩ := g.homeomorph.surjective ⟨x, hx⟩
  have he : (g ≫ U.ι) t = x := congrArg U.ι ht
  rw [← he]
  exact actualNodalPoint_of_openLift r _ t (hs _)

end WP.AlgebraicGeometry.MarkedCurves.Clutch
