import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelImageDescent

/-! Auxiliary sections on affine charts remove the need for markings
in constructible descent of prestable field fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S (A : Type) [CommRing A] := Spec (CommRingCat.of A)

variable {A : Type} [CommRing A] {X T : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S A) (p : X ⟶ S A)
    (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)

include E hE

private theorem model_point (t : T) : ∃ x : X, p x = q t := by
  let k := T.residueField t
  let y := T.fromSpecResidueField t
  obtain ⟨z⟩ := actualPrestableFieldFibre_nonempty (F.prestable.geometricFibres k y)
  let a := pullback.fst F.prestable.projection y
  refine ⟨pullback.snd q p (E.hom (a z)), ?_⟩
  change (pullback.snd q p ≫ p) (E.hom (a z)) = _
  rw [← pullback.condition, ← Scheme.Hom.comp_apply, ← Category.assoc, hE,
    Scheme.Hom.comp_apply]
  apply congrArg q
  change (pullback.fst F.prestable.projection y ≫ F.prestable.projection) z = t
  rw [pullback.condition, Scheme.Hom.comp_apply]
  exact T.fromSpecResidueField_apply t _

private theorem compared {B : Type} [CommRing B] (u : S B ⟶ S A) :
    let H := cartesianStableFamily F (pullback.fst q u)
    ∃ e : H.prestable.curve ≅ pullback (pullback.snd q u) (pullback.fst u p),
      e.hom ≫ pullback.fst _ _ = H.prestable.projection := by
  let v := pullback.fst q u
  let w := pullback.snd q u
  let f := F.prestable.projection
  let E' := E ≪≫ pullbackSymmetry q p
  have hE' : E'.hom ≫ pullback.snd p q = f := by simpa [E'] using hE
  let e := asIso (pullback.map f v (pullback.snd p q) v E'.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hE'.symm) (by simp))
  have he : e.hom ≫ pullback.snd (pullback.snd p q) v = pullback.snd f v := by
    simp [e, pullback.map]
  let D := e ≪≫ iteratedPullbackIso p q v ≪≫ pullback.congrHom rfl
    (show v ≫ q = w ≫ u from pullback.condition) ≪≫ pullbackSymmetry p (w ≫ u)
  let H := (IsPullback.of_hasPullback w (pullback.fst u p)).paste_vert
    (IsPullback.of_hasPullback u p)
  refine ⟨D ≪≫ H.isoPullback.symm, ?_⟩
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, H.isoPullback_inv_fst]
  change D.hom ≫ pullback.fst (w ≫ u) p = pullback.snd f v
  simp [D, pullback.congrHom, iteratedPullbackIso_snd, he]

set_option maxHeartbeats 2200000 in
-- A local diagonal section on the chart and Chevalley's theorem replace a global section.
/-- Through every original image point there is a constructible locus of
prestable fibres, even if the original family has no marked sections. -/
theorem exists_actualUnmarkedPrestableModel_constructibleStratum [IsNoetherianRing A]
    (b : S A ⟶ S ℂ) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hp : HasActualNodalFieldFibres p) (x : PrimeSpectrum A) (hx : x ∈ Set.range q) :
    ∃ W : Set (PrimeSpectrum A), IsConstructible W ∧ x ∈ W ∧
      W ⊆ actualPrestableModelFieldLocus p g := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨z, hz⟩ := model_point F q p E hE t
  obtain ⟨U, hU, hu, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := z) (by simp)
  let B := Γ(X, U)
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let i := hU.fromSpec
  let u := i ≫ p
  have hi : z ∈ i.opensRange := by
    change z ∈ hU.fromSpec.opensRange
    rw [hU.opensRange_fromSpec]
    exact hu
  obtain ⟨w, hw⟩ := hi
  have hw' : u w = q t := (congrArg p hw).trans hz
  obtain ⟨v, _, hv⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := u) t w hw'.symm
  let G := cartesianStableFamily F (pullback.fst q u)
  let P := pullback.fst u p
  let m := pullback.lift (𝟙 (S B)) i (show 𝟙 _ ≫ u = i ≫ p from Category.id_comp _)
  have hm : m ≫ P = 𝟙 _ := pullback.lift_fst _ _ _
  obtain ⟨e, he⟩ := compared F q p E hE u
  obtain ⟨W, hW, hwW, hgood⟩ := exists_actualPrestableModel_constructibleStratum
    (A := B) (u ≫ b) G (pullback.snd q u) P (actualNodalFieldFibres_pullback_fst p u hp)
      e he m hm w ⟨v, hv⟩
  let _ : LocallyOfFinitePresentation u := inferInstanceAs
    (LocallyOfFinitePresentation (hU.fromSpec ≫ p))
  let _ : QuasiCompact u := inferInstanceAs (QuasiCompact (hU.fromSpec ≫ p))
  exact ⟨u '' W, u.isConstructible_image hW, ⟨w, hwW, hw'⟩,
    (Set.image_mono hgood).trans (actualPrestableModelFieldLocus_image_subset p hp u)⟩

end WP.AlgebraicGeometry.MarkedCurves
