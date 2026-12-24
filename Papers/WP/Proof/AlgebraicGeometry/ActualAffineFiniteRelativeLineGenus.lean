import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineFamilyGenus

/-! The actual finite relative-line genus calculation works over any affine
noetherian base, via its own affine presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Topology
open WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualAffineLinePoint {R : Type} [CommRing R]
    (z : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ ρ : Polynomial ℂ →+* R, basePoint ℂ R ρ = z := by
  let ρ := (Spec.preimage z).hom.comp (Polynomial.evalRingHom (0 : ℂ))
  refine ⟨ρ, ?_⟩
  rw [basePoint, ← Spec.map_preimage z]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (Spec.preimage z).hom ((Polynomial.C r).eval 0) = (Spec.preimage z).hom r
  rw [Polynomial.eval_C]

private theorem actualFiniteMorphism_isoGroundChange {X Y T S : Scheme.{0}}
    (a : X ⟶ Y) [IsFinite a] (r : Y ⟶ T) (e : S ⟶ T) [IsIso e] :
    ∃ a' : pullback (a ≫ r) e ⟶ pullback r e,
      IsFinite a' ∧ a' ≫ pullback.snd r e = pullback.snd (a ≫ r) e := by
  let sX := asIso (pullback.fst (a ≫ r) e)
  let sY := asIso (pullback.fst r e)
  refine ⟨sX.hom ≫ a ≫ sY.inv, inferInstance, ?_⟩
  apply (cancel_mono e).mp
  have hy : sY.inv ≫ pullback.snd r e ≫ e = r := by
    rw [← pullback.condition]
    exact sY.inv_hom_id_assoc r
  simp only [Category.assoc, hy]
  exact pullback.condition

/-- Arithmetic genus is constructible on the original affine base of a
finite source over the original complex relative line. -/
theorem isConstructible_actualAffineFiniteRelativeLineGenus {X T : Scheme.{0}}
    [IsAffine T] [IsLocallyNoetherian T] (b : T ⟶ Spec (CommRingCat.of ℂ))
    (a : X ⟶ pullback (lineStructureMorphism ℂ) b) [IsFinite a] (n : ℕ) :
    IsConstructible {t : T | actualFamilyResidueGenus
      (a ≫ pullback.snd (lineStructureMorphism ℂ) b) t = n} := by
  let r := pullback.snd (lineStructureMorphism ℂ) b
  let p := a ≫ r
  let R : Type := Γ(T, ⊤)
  let : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩
  let e := T.isoSpec.inv
  let z := e ≫ b
  obtain ⟨ρ, hρ⟩ := actualAffineLinePoint z
  have H : IsPullback (pullback.fst r e ≫ pullback.fst (lineStructureMorphism ℂ) b)
      (pullback.snd r e) (lineStructureMorphism ℂ) (basePoint ℂ R ρ) := by
    rw [hρ]
    exact (IsPullback.of_hasPullback r e).paste_horiz
      (IsPullback.of_hasPullback (lineStructureMorphism ℂ) b)
  let L := H.isoPullback
  obtain ⟨a', hFin, ha'⟩ := actualFiniteMorphism_isoGroundChange a r e
  let : IsFinite a' := hFin
  let f : pullback p e ⟶ Line ℂ R ρ := a' ≫ L.hom
  let : IsFinite f := inferInstanceAs (IsFinite (a' ≫ L.hom))
  have hL : L.hom ≫ toBase ℂ R ρ = pullback.snd r e := H.isoPullback_hom_snd
  have hf : f ≫ toBase ℂ R ρ = pullback.snd p e := by
    change (a' ≫ L.hom) ≫ _ = _
    rw [Category.assoc, hL]
    exact ha'
  let : IsProper (lineStructureMorphism ℂ) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℂ
  let : IsProper r := inferInstanceAs (IsProper (pullback.snd (lineStructureMorphism ℂ) b))
  let : IsProper p := inferInstanceAs (IsProper (a ≫ r))
  apply isConstructible_actualFamilyResidueGenus_eq_of_cover p e n
  rw [← hf]
  exact isConstructible_actualFiniteRelativeLineFamilyGenus f n

end WP.AlgebraicGeometry.MarkedCurves
