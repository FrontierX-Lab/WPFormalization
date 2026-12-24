import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionDistinct

/-! Transfer the original family across a modification which separates two colliding labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {g n : ℕ}

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "A" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap V L
local notation "o" => IsLocalRing.closedPoint V

variable (G : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    (z : actualStableSelectedMarks Fin.castSuccEmb G hG ⟶
      cartesianStableFamily E (Spec.algebraMap V L))

local notation "x" => G.prestable.marks (Fin.last n)
local notation "p" => E.prestable.projection
local notation "j" => pullback.fst p η

open SepTree.Cutting

variable (D : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g (n + 1))
    (f : D.prestable.curve ⟶ E.prestable.curve)
    (hf : f ≫ E.prestable.projection = D.prestable.projection)
local notation "q" => D.prestable.projection
local notation "φ" => fibreMap η f hf
local notation "t" => cartesianStableFamily D η

omit [IsDomain V] [ValuationRing V] [IsFractionRing V L] in
theorem apply_modification
    (hold : ∀ i : Fin n, D.prestable.marks i.castSucc ≫ f = E.prestable.marks i)
    (hnew : η ≫ D.prestable.marks (Fin.last n) ≫ f = x ≫ z.iso.hom ≫ j)
    (hiso : IsIso φ) : Nonempty (G ⟶ t) := by
  let u := z.iso ≪≫ (asIso φ).symm
  have hu : u.hom ≫ φ = z.iso.hom := by
    simp [u]
  have hs : u.hom ≫ pullback.snd q η = G.prestable.projection := by
    rw [← fibreMap_snd η f hf, ← Category.assoc, hu]
    exact z.hom_over
  refine ⟨⟨u, hs, ?_⟩⟩
  intro i
  apply (cancel_mono φ).mp
  apply pullback.hom_ext
  · have hi : (t).prestable.marks i ≫ pullback.fst q η = η ≫ D.prestable.marks i :=
      cartesianMarks_fst _ _ _ D.prestable.section_eq i
    rw [Category.assoc _ u.hom, hu, Category.assoc ((t).prestable.marks i),
      fibreMap_fst, ← Category.assoc ((t).prestable.marks i), hi, Category.assoc η]
    induction i using Fin.lastCases with
    | last => rw [Category.assoc]; exact hnew.symm
    | cast i =>
      have hz : G.prestable.marks i.castSucc ≫ z.iso.hom =
          (cartesianStableFamily E η).prestable.marks i := z.marks i
      rw [hold, hz]
      exact cartesianMarks_fst _ _ _ E.prestable.section_eq i
  · rw [Category.assoc, fibreMap_snd, Category.assoc, hs, G.prestable.section_eq,
      Category.assoc, fibreMap_snd]
    exact ((t).prestable.section_eq _).symm

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
