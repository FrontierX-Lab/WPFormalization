import Papers.WP.Proof.AlgebraicGeometry.ActualClutchChartDrop

/-! Cartesian comparisons extend across a common attaching section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

open Detach

variable {S S' X Y Z X' Y' Z' : Scheme.{0}}
    {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    {p' : X' ⟶ S'} {q' : Y' ⟶ S'} {r' : Z' ⟶ S'}
    {a' : S' ⟶ X'} {b' : S' ⟶ Y'} {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} {f : S ⟶ S'}

private theorem section_comparison (ha : a ≫ p = 𝟙 _) (ha' : a' ≫ p' = 𝟙 _)
    (hu : IsPullback u p p' f) (ea : a ≫ u = f ≫ a') :
    sec f ha' ≫ hu.isoPullback.inv = a := by
  apply (cancel_mono hu.isoPullback.hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply pullback.hom_ext
  · rw [sec_fst,Category.assoc,hu.isoPullback_hom_fst,ea]
  rw [sec_snd,Category.assoc,hu.isoPullback_hom_snd,ha]

set_option maxHeartbeats 950000 in
-- Identify the two closed unions by their original pushout squares.
theorem extend_cartesian [IsClosedImmersion i'] [IsClosedImmersion j']
    [IsReduced (pullback r' f)]
    (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _) (hi : i ≫ r = p) (hj : j ≫ r = q)
    (ha' : a' ≫ p' = 𝟙 _) (hb' : b' ≫ q' = 𝟙 _) (hi' : i' ≫ r' = p') (hj' : j' ≫ r' = q')
    (H : IsPushout a b i j) (h' : IsPullback a' b' i' j')
    (hc : Set.range i' ∪ Set.range j' = Set.univ)
    (hu : IsPullback u p p' f) (hv : IsPullback v q q' f)
    (ea : a ≫ u = f ≫ a') (eb : b ≫ v = f ≫ b') :
    ∃ w : Z ⟶ Z', IsPullback w r r' f ∧ i ≫ w = u ≫ i' ∧ j ≫ w = v ≫ j' := by
  obtain ⟨_,_,hs,hw⟩ := Detach.cover ha' hb' hi' hj' h' hc f
  let l := hu.isoPullback.hom ≫ fibreMap f i' hi'
  let t := hv.isoPullback.hom ≫ fibreMap f j' hj'
  have H' : IsPushout a b l t := by
    apply (pushout_of_cover hs hw).of_iso (Iso.refl _) hu.isoPullback.symm
      hv.isoPullback.symm (Iso.refl _)
    · exact (section_comparison ha ha' hu ea).trans (Category.id_comp _).symm
    · exact (section_comparison hb hb' hv eb).trans (Category.id_comp _).symm
    · simp [l]
    · simp [t]
  let _ := H.hasPushout
  let e := H.isoPushout ≪≫ H'.isoPushout.symm
  have hl : i ≫ e.hom = l := by simp [e]
  have ht : j ≫ e.hom = t := by simp [e]
  have he : e.hom ≫ pullback.snd r' f = r := by
    apply H.hom_ext
    · rw [← Category.assoc,hl,hi]
      unfold l
      rw [Category.assoc,fibreMap_snd,hu.isoPullback_hom_snd]
    · rw [← Category.assoc,ht,hj]
      unfold t
      rw [Category.assoc,fibreMap_snd,hv.isoPullback_hom_snd]
  refine ⟨e.hom ≫ pullback.fst r' f, IsPullback.of_iso_pullback ⟨?_⟩ e rfl he,?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,he]
  · rw [← Category.assoc,hl]
    unfold l
    rw [Category.assoc,fibreMap_fst,← Category.assoc,hu.isoPullback_hom_fst]
  · rw [← Category.assoc,ht]
    unfold t
    rw [Category.assoc,fibreMap_fst,← Category.assoc,hv.isoPullback_hom_fst]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
