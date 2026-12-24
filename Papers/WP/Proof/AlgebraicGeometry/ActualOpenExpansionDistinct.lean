import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRationalFamily

/-! The colliding labels are distinct after restriction to the generic point. -/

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

omit [IsDomain V] [ValuationRing V] [IsFractionRing V L] in
theorem distinct (a : A ⟶ E.prestable.curve) (i : Fin n)
    (ha : η ≫ a = x ≫ z.iso.hom ≫ j) : η ≫ a ≠ η ≫ E.prestable.marks i := by
  intro he
  have H : x ≫ z.iso.hom = (cartesianStableFamily E η).prestable.marks i := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← ha, he]
      exact (cartesianMarks_fst _ _ _ E.prestable.section_eq i).symm
    · rw [Category.assoc, show z.iso.hom ≫ pullback.snd p η =
        G.prestable.projection from z.hom_over, G.prestable.section_eq]
      exact ((cartesianStableFamily E η).prestable.section_eq i).symm
  have heq : x = G.prestable.marks i.castSucc := (cancel_mono z.iso.hom).mp
    (H.trans (z.marks i).symm)
  let y := IsLocalRing.closedPoint L
  exact Set.disjoint_left.mp (G.prestable.disjoint (Ne.symm (Fin.castSucc_ne_last i)))
    (Set.mem_range_self y) ⟨y, (congrArg
      (fun g : k ⟶ G.prestable.curve => g y) heq).symm⟩

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
