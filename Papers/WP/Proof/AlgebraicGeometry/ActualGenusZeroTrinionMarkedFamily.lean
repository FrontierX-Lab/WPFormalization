import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroTrinionFieldClassification

/-! The geometric stability of an actual rational trinion supplies the
finite-automorphism condition of the original stable marked groupoid. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

local notation "q" => pullback.snd F.prestable.projection y
local notation "s" => fibreMarks F.prestable y

/-- Every marked automorphism of an actual field trinion is literally
the identity on its original family and ordered sections. -/
theorem actualGenusZeroTrinionFibre_automorphism_subsingleton :
    Subsingleton (MarkedFamilyIso q q s s) := by
  let h := actualGenusZeroTrinionFibre_markedIso_unique F K y
  refine ⟨fun a b => ?_⟩
  have hh := (h.uniq (a.trans h.default)).trans (h.uniq (b.trans h.default)).symm
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_mono h.default.iso.hom).mp
  exact congrArg (fun j => j.iso.hom) hh

/-- The actual same original relative curve and sections, now furnished
with the finite geometric automorphisms required by the marked groupoid. -/
def actualGenusZeroTrinionStableMarkedFamily : StableMarkedCurveFamily S 0 3 where
  prestable := F.prestable
  stable := by
    intro K _ _ y
    let : Subsingleton (MarkedFamilyIso (pullback.snd F.prestable.projection y)
        (pullback.snd F.prestable.projection y)
        (fibreMarks F.prestable y) (fibreMarks F.prestable y)) :=
      actualGenusZeroTrinionFibre_automorphism_subsingleton F K y
    infer_instance

end WP.AlgebraicGeometry.MarkedCurves
