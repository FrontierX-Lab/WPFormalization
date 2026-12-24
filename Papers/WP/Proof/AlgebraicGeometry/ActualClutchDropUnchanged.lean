import Papers.WP.Proof.AlgebraicGeometry.ActualClutchResidualAway

/-! Actual contraction is unchanged on the complement of the image of the removed mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

variable {A : StableMarkedCurveFamily S g (n + 1)}

theorem Drop.unchanged (D : Drop A) [IsReduced D.old.prestable.curve] (h : D.AwayImage)
    (B : D.old.prestable.curve.Opens)
    (hB : ∀ y ∈ B, y ∉ Set.range (A.prestable.marks 0 ≫ D.c)) :
    IsIso (D.c ∣_ B) := by
  let _ := A.prestable.proper
  let _ := D.old.prestable.proper
  let _ : IsProper D.c := by
    have : IsProper (D.c ≫ D.old.prestable.projection) := by rw [D.over_base]; infer_instance
    exact IsProper.of_comp D.c D.old.prestable.projection
  let _ : Mono (D.c ∣_ B) := Away.mono h B hB
  let _ : IsClosedImmersion (D.c ∣_ B) :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩
  let _ : Surjective (D.c ∣_ B) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict D.c B).flip D.onto
  exact isIso_of_isClosedImmersion_of_surjective _

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
