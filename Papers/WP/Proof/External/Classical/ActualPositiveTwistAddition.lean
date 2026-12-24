import Papers.WP.Proof.External.Classical.ActualInternalHomInterchange
import Papers.WP.Proof.External.Classical.ActualFramedPowerHomShift

/-! Positive twists by arbitrary powers, their addition law and restriction sequences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (L : X.Modules)
local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf

variable {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

local notation "P" => columnPower L O F
local notation "E" => actualFramedLinePower_overFrame L O F

/-- The same unit cover trivializes the dual. -/
def lineDualFrame (i : ι) : (lineDual L).over (O i) ≅ (𝒪).over (O i) :=
  overHomFrameIso X L 𝒪 (F i)

/-- The two opposite twists also cancel in the reverse order. -/
def lineTwist_cancel_rev (hO : iSup O = ⊤) (N : X.Modules) :
    homSheaf X L (lineTwist L N) ≅ N :=
  internalHomSwapIso L (lineDual L) N ≪≫ lineTwist_cancel L O hO F N

/-- Positive twists add on arbitrary modules, including curve direct images. -/
def lineTwist_add (hO : iSup O = ⊤) (N : X.Modules) (i j : ℕ) :
    lineTwist (P i) (lineTwist (P j) N) ≅ lineTwist (P (i + j)) N := by
  let Z := lineTwist (P (i + j)) N
  let c := (lineTwist_cancel_rev (P (i + j)) O (E (i + j)) hO N).symm ≪≫
    negativeTwist_add L O F hO Z i j
  let e := homIso X (Iso.refl (lineDual (P i))) c ≪≫
    lineTwist_cancel (P i) O hO (E i) (negativeTwist L Z O F j)
  exact internalHomSwapIso (lineDual (P i)) (lineDual (P j)) N ≪≫
    homIso X (Iso.refl (lineDual (P j))) e ≪≫ lineTwist_cancel (P j) O hO (E j) Z

/-- Twisting the unit module gives back the original power. -/
def lineTwist_unit (hO : iSup O = ⊤) (i : ℕ) : lineTwist (P i) 𝒪 ≅ P i :=
  homIso X (Iso.refl (lineDual (P i))) (columnPower_zero L O F hO).symm ≪≫
    lineTwist_columnPower L O F hO 0 i ≪≫ eqToIso (congrArg P (zero_add i))

/-- A line twist preserves the restriction sequence for every positive power. -/
theorem positive_power_sequence (hO : iSup O = ⊤) {A B D : X.Modules}
    (s : RestrictionSequence A B D) (i : ℕ) :
    RestrictionSequence (lineTwist (P i) A) (lineTwist (P i) B) (lineTwist (P i) D) :=
  s.twist (lineDual (P i)) O hO (lineDualFrame (P i) O (E i))

variable {K : Type} [Field K] {q : X ⟶ Spec (CommRingCat.of K)}

/-- Positive twists preserve the actual point module in the quotient. -/
theorem positive_power_point_sequence (hO : iSup O = ⊤) {A B : X.Modules}
    {C : SurfacePointCut q} (s : RestrictionSequence A B (pointSheaf C)) (i : ℕ) :
    RestrictionSequence (lineTwist (P i) A) (lineTwist (P i) B) (pointSheaf C) :=
  s.twistPoint (lineDual (P i)) O hO (lineDualFrame (P i) O (E i))

/-- Successive positive steps on a curve all use the original point quotient. -/
theorem positive_step_point (hO : iSup O = ⊤) {A : X.Modules} {C : SurfacePointCut q}
    (s : RestrictionSequence A (lineTwist (P 1) A) (pointSheaf C)) (i : ℕ) :
    RestrictionSequence (lineTwist (P i) A) (lineTwist (P (i + 1)) A) (pointSheaf C) :=
  (positive_power_point_sequence L O F hO s i).transport (Iso.refl _)
    (lineTwist_add L O F hO A i 1).symm (Iso.refl _)

end WP.NefFoundations.NativeCuts
