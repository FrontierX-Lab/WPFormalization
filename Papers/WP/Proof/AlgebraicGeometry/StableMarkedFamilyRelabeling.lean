import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Relabelling the sections in the actual stable-family groupoid. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ}

/-- Reorder the specified sections of the same actual prestable family. -/
def relabelPointedPrestableFamily (F : PointedPrestableFamily S g n)
    (σ : Equiv.Perm (Fin n)) : PointedPrestableFamily S g n :=
  { F with
    marks := F.marks ∘ σ
    section_eq := fun j => F.section_eq (σ j)
    disjoint := by
      intro i j hij
      exact F.disjoint (fun h => hij (σ.injective h))
    smoothMarks := fun j => F.smoothMarks (σ j) }

/-- Relabelling preserves the actual stable family condition because a
fibre automorphism fixes the same sections in a different order. -/
def relabelStableFamily (F : StableMarkedCurveFamily S g n)
    (σ : Equiv.Perm (Fin n)) : StableMarkedCurveFamily S g n := by
  refine ⟨relabelPointedPrestableFamily F.prestable σ, ?_⟩
  intro K _ _ y
  let p := pullback.snd F.prestable.projection y
  let s := fibreMarks F.prestable y
  let : Finite (MarkedFamilyIso p p s s) := F.stable K y
  change Finite (MarkedFamilyIso p p (s ∘ σ) (s ∘ σ))
  let undo (e : MarkedFamilyIso p p (s ∘ σ) (s ∘ σ)) : MarkedFamilyIso p p s s :=
    ⟨e.iso, e.hom_over, fun j => by
      simpa only [Function.comp_apply, σ.apply_symm_apply] using e.marks (σ.symm j)⟩
  apply Finite.of_injective undo
  intro e e' h
  apply MarkedFamilyIso.ext_iso
  exact congrArg (fun k : MarkedFamilyIso p p s s => k.iso) h

/-- Relabelling acts on the groupoid of schemes and stable ordered sections. -/
def relabelStableFamilyFunctor (σ : Equiv.Perm (Fin n)) :
    StableMarkedCurveFamily S g n ⥤ StableMarkedCurveFamily S g n where
  obj F := relabelStableFamily F σ
  map e := ⟨e.iso, e.hom_over, fun j => e.marks (σ j)⟩
  map_id _ := MarkedFamilyIso.ext_iso rfl
  map_comp _ _ := MarkedFamilyIso.ext_iso rfl

/-- Applying the inverse permutation identifies the original sections
by the identity on the original curve. -/
def relabelStableFamily_cancel (F : StableMarkedCurveFamily S g n)
    (σ : Equiv.Perm (Fin n)) :
    relabelStableFamily (relabelStableFamily F σ) σ.symm ≅ F :=
  asIso (show relabelStableFamily (relabelStableFamily F σ) σ.symm ⟶ F from
    ⟨Iso.refl _, Category.id_comp _, fun j => by
      change F.prestable.marks (σ (σ.symm j)) ≫ 𝟙 _ = F.prestable.marks j
      rw [σ.apply_symm_apply, Category.comp_id]⟩)

/-- Relabelling commutes with the actual Cartesian family, through
the identity on its existing pullback scheme. -/
def relabelStableFamily_cartesianIso (F : StableMarkedCurveFamily S g n)
    (σ : Equiv.Perm (Fin n)) (f : T ⟶ S) :
    relabelStableFamily (cartesianStableFamily F f) σ ≅
      cartesianStableFamily (relabelStableFamily F σ) f :=
  asIso (show relabelStableFamily (cartesianStableFamily F f) σ ⟶
      cartesianStableFamily (relabelStableFamily F σ) f from
    ⟨Iso.refl _, Category.id_comp _, fun j => by
      change (cartesianStableFamily F f).prestable.marks (σ j) ≫ 𝟙 _ =
        (cartesianStableFamily F f).prestable.marks (σ j)
      exact Category.comp_id _⟩)

end WP.AlgebraicGeometry.MarkedCurves
