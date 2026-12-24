import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure

/-! A marked automorphism of the expanded geometric fibre is determined after contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}}
    [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (t : Spec (CommRingCat.of K) ⟶ F.prestable.curve)

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev r := pullback.snd (q F) t
private abbrev c := actualPullbackUniversalSectionContraction F t
private abbrev w := actualPullbackUniversalOriginalSection F t
private abbrev X := actualMarkedFamilyOfUniversalSection F t
private abbrev z := (X F t).prestable.marks 0

set_option maxRecDepth 5600 in
set_option maxHeartbeats 3600000 in
-- The cover by the punctured curve and the genuine exceptional line detects equality.
/-- A contraction of an expansion at an arbitrary geometric point has trivial
kernel on automorphisms fixing the new mark. -/
theorem actualPullbackUniversalSectionContraction_field_rigid
    (a : (X F t).prestable.curve ≅ (X F t).prestable.curve)
    (ha : a.hom ≫ c F t = c F t) (hz : z F t ≫ a.hom = z F t) : a = Iso.refl _ := by
  rcases actualPullbackUniversalSectionContraction_fieldGeometry F t with hi | hL
  · apply Iso.ext
    apply (cancel_mono (c F t)).mp
    exact ha.trans (Category.id_comp _).symm
  obtain ⟨L⟩ := hL
  let _ : IsReduced (X F t).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced
      (stableUnpointedUniversalStableMarkedFamily F).prestable t
  have hc : c F t ≫ r F t = (X F t).prestable.projection :=
    actualPullbackUniversalSectionContraction_snd F t
  let _ : IsProper (c F t ≫ r F t) := hc.symm ▸ (X F t).prestable.proper
  have ht : w F t ≫ r F t = 𝟙 _ := pullback.lift_snd _ _ _
  have hU : pullback.fst (q F) t ⁻¹ᵁ markingSupportComplement (pullback.diagonal (p F)).ker =
      actualContractionOldMarkComplement (r F t) (w F t) ht := by
    ext x
    exact not_congr (actualPullbackUniversalOriginalSection_mem_support_iff F t x)
  let _ : IsIso (c F t ∣_ actualContractionOldMarkComplement (r F t) (w F t) ht) := by
    rw [← hU]
    exact actualPullbackUniversalSectionContraction_off_mark_isIso F t
  have hRange : Set.range (w F t) = {w F t (IsLocalRing.closedPoint K)} :=
    Set.range_eq_singleton (fun y => congrArg (w F t) (Subsingleton.elim _ _))
  apply actualContraction_rigid_of_exceptionalProjectiveLine (c F t) (r F t) (w F t) ht
    L.cartesian L.r L.hr a ha
  · rw [L.mark]
    exact hz
  · change _ ∈ closure ((c F t) ⁻¹' (Set.range (w F t))ᶜ)
    rw [hRange]
    exact L.zeroAttachment
  · change _ ∈ closure ((c F t) ⁻¹' (Set.range (w F t))ᶜ)
    rw [hRange]
    exact L.infinityAttachment

variable (s : S ⟶ F.prestable.curve) (y : Spec (CommRingCat.of K) ⟶ S)
private abbrev A := actualMarkedFamilyOfUniversalSection F s
private abbrev Q := stableUnpointedUniversalDiagonalProj_toNewPoint F
private abbrev e := iteratedPullbackIso (Q F) s y
private abbrev v := (e F s y).hom ≫ actualUniversalSectionContraction F (y ≫ s)
private abbrev B := cartesianStableFamily (A F s) y

omit [IsAlgClosed K] in
private theorem original :
    v F s y ≫ pullback.fst (p F) ((y ≫ s) ≫ p F) =
       pullback.fst (A F s).prestable.projection y ≫ actualUniversalExpansionToOriginal F s := by
  unfold v e actualUniversalExpansionToOriginal actualUniversalSectionContraction
  simp only [Category.assoc, iteratedPullbackIso_fst,
    actualPullbackUniversalSectionContraction_fst_assoc, iteratedPullbackIso_fst_assoc]
  rfl

omit [IsAlgClosed K] in
private theorem base :
    v F s y ≫ pullback.snd (p F) ((y ≫ s) ≫ p F) = (B F s y).prestable.projection := by
  unfold v actualUniversalSectionContraction
  rw [Category.assoc, Category.assoc, iteratedPullbackIso_snd,
    actualPullbackUniversalSectionContraction_snd]
  exact iteratedPullbackIso_snd (Q F) s y

set_option maxRecDepth 5600 in
set_option maxHeartbeats 4000000 in
-- Conjugate the automorphism through the iterated pullback on the marked fibre.
/-- Equality with the original map into the unmarked family detects the identity
on each actual marked geometric fibre of the expansion. -/
theorem actualUniversalExpansion_field_rigid (a : B F s y ⟶ B F s y)
    (ha : a.iso.hom ≫ pullback.fst (A F s).prestable.projection y ≫
      actualUniversalExpansionToOriginal F s =
      pullback.fst (A F s).prestable.projection y ≫ actualUniversalExpansionToOriginal F s) :
    a = 𝟙 _ := by
  have hv : a.iso.hom ≫ v F s y = v F s y := by
    apply pullback.hom_ext
    · rw [Category.assoc, original]
      exact ha
    · rw [Category.assoc, base]
      exact a.hom_over
  let i := e F s y
  let j := i.symm ≪≫ a.iso ≪≫ i
  have hw : j.hom ≫ c F (y ≫ s) = c F (y ≫ s) := by
    apply (cancel_mono (iteratedPullbackIso (p F) (p F) (y ≫ s)).hom).mp
    rw [Category.assoc j.hom]
    change j.hom ≫ actualUniversalSectionContraction F (y ≫ s) = _
    rw [show j.hom = i.inv ≫ a.iso.hom ≫ i.hom from rfl, Category.assoc i.inv,
      Category.assoc a.iso.hom]
    exact (congrArg (fun f => i.inv ≫ f) hv).trans (i.inv_hom_id_assoc _)
  have hz : z F (y ≫ s) ≫ j.hom = z F (y ≫ s) := by
    let P := (stableUnpointedUniversalStableMarkedFamily F).prestable
    have hm : z F (y ≫ s) ≫ i.inv = (B F s y).prestable.marks 0 :=
      (iteratedCartesianMarkedIso P.projection s y P.marks P.section_eq).symm.marks 0
    rw [show j.hom = i.inv ≫ a.iso.hom ≫ i.hom from rfl, ← Category.assoc, hm,
      ← Category.assoc, a.marks, ← hm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hj := actualPullbackUniversalSectionContraction_field_rigid F (y ≫ s) j hw hz
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hj' : i.inv ≫ a.iso.hom ≫ i.hom = 𝟙 _ := congrArg Iso.hom hj
  change a.iso.hom = 𝟙 _
  apply (cancel_epi i.inv).mp
  apply (cancel_mono i.hom).mp
  rw [Category.assoc, hj']
  change 𝟙 _ = (i.inv ≫ 𝟙 (pullback (pullback.snd (Q F) s) y)) ≫ i.hom
  rw [Category.comp_id, Iso.inv_hom_id]

end WP.AlgebraicGeometry.MarkedCurves
