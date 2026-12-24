import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction

/-! The two affine charts can belong to different bases. The family on
the source chart is a marked pullback of the family on the target chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
  (y : T ⟶ S) {i : T.affineOpens} {j : S.affineOpens} (h : i.val ≤ y ⁻¹ᵁ j.val)

private abbrev B := cartesianStableFamily F y
private abbrev a := Spec.map (y.appLE j.val i.val h)
private abbrev p (i : T.affineOpens) :=
  pullback.snd (B F y).prestable.projection (stableAffineOpenBase i)
private abbrev q (j : S.affineOpens) := pullback.snd F.prestable.projection (stableAffineOpenBase j)
private abbrev t (i : T.affineOpens) :=
  stableFamilyAffineOpenTotal (B F y) i ≫ pullback.fst F.prestable.projection y

private theorem sq :
    IsPullback (t F y i) (p F y i) F.prestable.projection (a y h ≫ stableAffineOpenBase j) := by
  have he : a y h ≫ stableAffineOpenBase j = stableAffineOpenBase i ≫ y :=
    IsAffineOpen.SpecMap_appLE_fromSpec y j.property i.property h
  rw [he]
  let P := IsPullback.of_hasPullback (B F y).prestable.projection (stableAffineOpenBase i)
  exact P.paste_horiz (IsPullback.of_hasPullback F.prestable.projection y)

/-- Map of the two original affine curves, covering the indicated map of affine opens. -/
def actualStableAffineChange :
    (stableFamilyAffineOpen (B F y) i).prestable.curve ⟶
      (stableFamilyAffineOpen F j).prestable.curve :=
  pullback.lift (t F y i) (p F y i ≫ a y h)
    ((sq F y h).w.trans (Category.assoc _ _ _).symm)

theorem actualStableAffineChange_total :
    actualStableAffineChange F y h ≫ stableFamilyAffineOpenTotal F j =
      stableFamilyAffineOpenTotal (B F y) i ≫ pullback.fst F.prestable.projection y :=
  pullback.lift_fst _ _ _

theorem actualStableAffineChange_cartesian :
    IsPullback (actualStableAffineChange F y h) (p F y i) (q F j) (a y h) := by
  have H : IsPullback (actualStableAffineChange F y h ≫ stableFamilyAffineOpenTotal F j)
      (p F y i) F.prestable.projection (a y h ≫ stableAffineOpenBase j) := by
    rw [actualStableAffineChange_total]
    exact sq F y h
  exact H.of_right (show actualStableAffineChange F y h ≫ q F j = p F y i ≫ a y h from
    pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback F.prestable.projection (stableAffineOpenBase j))

private abbrev m {U : Scheme.{0}} (G : StableMarkedCurveFamily U g n) (k : U.affineOpens) :=
  cartesianMarks G.prestable.projection (stableAffineOpenBase k)
    G.prestable.marks G.prestable.section_eq

set_option maxHeartbeats 1800000 in
-- The first projection sees the original mark and the second one sees the affine base.
/-- This isomorphism respects all sections, including when the ground map is nonflat. -/
def actualStableAffineChange_marked :
    MarkedFamilyIso (p F y i)
      (cartesianStableFamily (stableFamilyAffineOpen F j) (a y h)).prestable.projection
      (stableFamilyAffineOpen (B F y) i).prestable.marks
      (cartesianStableFamily (stableFamilyAffineOpen F j) (a y h)).prestable.marks where
  iso := (actualStableAffineChange_cartesian F y h).isoPullback
  hom_over := (actualStableAffineChange_cartesian F y h).isoPullback_hom_snd
  marks k := by
    let P := actualStableAffineChange_cartesian F y h
    let hs := cartesianMarks_snd F.prestable.projection (stableAffineOpenBase j)
      F.prestable.marks F.prestable.section_eq
    have ht : m (B F y) i k ≫ p F y i = 𝟙 _ := cartesianMarks_snd _ _ _ _ _
    have hu : m F j k ≫ q F j = 𝟙 _ := hs k
    change m (B F y) i k ≫ P.isoPullback.hom =
      cartesianMarks (q F j) (a y h) (m F j) hs k
    apply pullback.hom_ext
    · rw [Category.assoc, P.isoPullback_hom_fst, cartesianMarks_fst]
      apply pullback.hom_ext
      · change (m (B F y) i k ≫ actualStableAffineChange F y h) ≫ stableFamilyAffineOpenTotal F j =
          (a y h ≫ m F j k) ≫ stableFamilyAffineOpenTotal F j
        have hx : m (B F y) i k ≫ stableFamilyAffineOpenTotal (B F y) i =
            stableAffineOpenBase i ≫ (B F y).prestable.marks k := cartesianMarks_fst _ _ _ _ _
        have hz : (B F y).prestable.marks k ≫ pullback.fst F.prestable.projection y =
            y ≫ F.prestable.marks k :=
          cartesianMarks_fst F.prestable.projection y F.prestable.marks F.prestable.section_eq k
        have hw : m F j k ≫ stableFamilyAffineOpenTotal F j =
            stableAffineOpenBase j ≫ F.prestable.marks k := cartesianMarks_fst _ _ _ _ _
        have he : a y h ≫ stableAffineOpenBase j = stableAffineOpenBase i ≫ y :=
          IsAffineOpen.SpecMap_appLE_fromSpec y j.property i.property h
        rw [Category.assoc, actualStableAffineChange_total, ← Category.assoc, hx, Category.assoc,
          hz, Category.assoc (a y h), hw, ← Category.assoc (a y h), he, Category.assoc]
      · change (m (B F y) i k ≫ actualStableAffineChange F y h) ≫ q F j = (a y h ≫ m F j k) ≫ q F j
        rw [Category.assoc, P.w, ← Category.assoc, ht, Category.id_comp, Category.assoc, hu,
          Category.comp_id]
    · rw [Category.assoc, P.isoPullback_hom_snd, ht, cartesianMarks_snd]

end WP.AlgebraicGeometry.MarkedCurves
