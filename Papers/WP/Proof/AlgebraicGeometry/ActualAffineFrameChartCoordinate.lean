import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleFrame

/-! Restrict a coordinate of an actual affine frame to the actual affine opens it covers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
    {x : X} (F : ActualRelativeCanonicalModuleFrame p x)

private abbrev U := F.originalOpen
private abbrev A := Spec F.ring
private abbrev hU := F.originalOpen_isAffine
private abbrev f := F.toOriginal
private abbrev j := F.fromAffineOpen (hU F) (le_rfl : U F ≤ U F)
private abbrev toChart : Γ(X, U F) ⟶ Γ(A F, ⊤) :=
  (f F).appLE (U F) ⊤ ((f F).preimage_opensRange).ge

/-- A coordinate on the actual affine chart, read as a section on its image. -/
def actualAffineFrameChartCoordinate (a : F.ring) : Γ(X, U F) := (Spec.preimage (j F)) a

private theorem comparison_toOriginal :
    Spec.map (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom) ≫ (hU F).fromSpec = f F := by
  have sq := IsAffineOpen.SpecMap_appLE_fromSpec (f F) (hU F) (isAffineOpen_top (A F))
    ((f F).preimage_opensRange).ge
  rw [IsAffineOpen.fromSpec_top, Iso.eq_inv_comp, Scheme.isoSpec_Spec_hom] at sq
  rw [Spec.map_comp, Category.assoc]
  exact sq

private theorem comparison_rightInverse :
    Spec.preimage (j F) ≫ toChart F ≫ (Scheme.ΓSpecIso F.ring).hom = 𝟙 _ := by
  have hi := F.fromAffineOpen_comp (hU F) (le_rfl : U F ≤ U F)
  have hh : Spec.map (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom) ≫ j F = 𝟙 (A F) := by
    apply (cancel_mono (f F)).mp
    rw [Category.assoc, hi, comparison_toOriginal, Category.id_comp]
  have hc := Spec.preimage_comp (Spec.map (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom)) (j F)
  rw [hh, Spec.preimage_id, Spec.preimage_map] at hc
  exact hc.symm

private theorem comparison_leftInverse :
    (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom) ≫ Spec.preimage (j F) = 𝟙 _ := by
  have hi := F.fromAffineOpen_comp (hU F) (le_rfl : U F ≤ U F)
  have hh : j F ≫ Spec.map (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom) =
      𝟙 (Spec Γ(X, U F)) := by
    apply (cancel_mono (hU F).fromSpec).mp
    rw [Category.assoc, comparison_toOriginal, hi, Category.id_comp]
  have hc := Spec.preimage_comp (j F) (Spec.map (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom))
  rw [hh, Spec.preimage_id, Spec.preimage_map] at hc
  exact hc.symm

/-- Pulling the actual coordinate back to its own chart reads the given coordinate. -/
theorem actualAffineFrameChartCoordinate_appLE (a : F.ring) :
    toChart F (F.actualAffineFrameChartCoordinate a) = (Scheme.ΓSpecIso F.ring).inv a := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso F.ring).hom).1
  change (Spec.preimage (j F) ≫ toChart F ≫ (Scheme.ΓSpecIso F.ring).hom) a = _
  exact (ConcreteCategory.congr_hom (comparison_rightInverse F) a).trans
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso F.ring) a).symm

/-- A regular coordinate remains regular as an actual section over the open frame. -/
theorem actualAffineFrameChartCoordinate_regular (a : F.ring)
    (ha : a ∈ nonZeroDivisorsRight F.ring) :
    F.actualAffineFrameChartCoordinate a ∈ nonZeroDivisorsRight Γ(X, U F) := by
  let r : Γ(X, U F) →+* F.ring := (toChart F ≫ (Scheme.ΓSpecIso F.ring).hom).hom
  have hinj : Function.Injective r := by
    apply Function.LeftInverse.injective (g := fun b => (Spec.preimage (j F)) b)
    intro b
    exact ConcreteCategory.congr_hom (comparison_leftInverse F) b
  have hr : r (F.actualAffineFrameChartCoordinate a) = a :=
    ConcreteCategory.congr_hom (comparison_rightInverse F) a
  intro b hb
  apply hinj
  rw [map_zero]
  apply ha (r b)
  have h := congrArg r hb
  rw [map_mul, hr, map_zero] at h
  exact h

/-- Further restriction gives the coordinate map of that very same original affine subopen. -/
theorem actualAffineFrameChartCoordinate_restrict {W : X.Opens}
    (hW : IsAffineOpen W) (h : W ≤ U F) (a : F.ring) :
    X.presheaf.map (homOfLE h).op (F.actualAffineFrameChartCoordinate a) =
      (Spec.preimage (F.fromAffineOpen hW h)) a := by
  have sq := F.fromAffineOpen_subopen (hU F) hW h (le_rfl : U F ≤ U F)
  rw [actualAffineSubopenMap_eq_Spec_map (hU F) hW h] at sq
  have hp := Spec.preimage_comp (Spec.map (X.presheaf.map (homOfLE h).op)) (j F)
  rw [sq, Spec.preimage_map] at hp
  exact ConcreteCategory.congr_hom hp.symm a

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
