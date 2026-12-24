import Papers.WP.Proof.External.Classical.ActualPositiveTwistAddition

/-!
# The actual mixed grid from two closed curves

The two surface restrictions are obtained by twisting the two original
closed-ideal sequences. Only the three original cuts on the curves are
used for the point sequences. No family of restriction maps is assumed.
-/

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

open WP.Geometry.SectionConormal

variable (M : X.Modules) {κ : Type} (W : κ → X.Opens)
    (G : ∀ j, M.over (W j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W j)))
    (hO : iSup O = ⊤) (hW : iSup W = ⊤)

local notation "Q" => columnPower M W G
local notation "S" => twistGrid L M O W F G

/-- The actual negative-positive twists of a module on the surface. -/
def mixedTwist (A : X.Modules) (i j : ℕ) : X.Modules :=
  negativeTwist L (lineTwist (Q j) A) O F i

local notation "R" => mixedTwist L O F M W G

/-- Opposite twists cancel one step at every positive exponent. -/
def lineTwist_succ_cancel (A : X.Modules) (j : ℕ) (hw : iSup W = ⊤) :
    lineTwist (Q (j + 1)) (homSheaf X (Q 1) A) ≅ lineTwist (Q j) A :=
  (lineTwist_add M W G hw (homSheaf X (Q 1) A) j 1).symm ≪≫
    homIso X (Iso.refl _) (lineTwist_cancel (Q 1) W hw
      (actualFramedLinePower_overFrame M W G 1) A)

/-- The actual structure sheaf of the closed subscheme on the surface. -/
abbrev cutModule {Y : Scheme.{0}} (a : Y ⟶ X) :=
  (Scheme.Modules.pushforward a).obj (unit Y)

include hO hW in
/-- The whole negative-axis sequence comes from the first closed ideal. -/
theorem mixedTwist_row {Y : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a]
    (ha : lineDual (P 1) ≅ ideal a) (i j : ℕ) :
    RestrictionSequence (S (i + 1) j) (S i j) (R (cutModule a) i j) := by
  apply twistGrid_row_sequence L O hO F M W G j
  let e := lineTwist_unit M W G hW j
  let t := internalHomSwapIso (lineDual (Q j)) (P 1) (unit X) ≪≫
    homIso X (Iso.refl (P 1)) e
  have hs := (closed_ideal_sequence a).transport ha (Iso.refl _) (Iso.refl _)
  exact (positive_power_sequence M W G hW hs j).transport t.symm e.symm (Iso.refl _)

include hO hW in
/-- The positive-axis quotient carries the upper exponent j+1. -/
theorem mixedTwist_column {Y : Scheme.{0}} (b : Y ⟶ X) [IsClosedImmersion b]
    (hb : lineDual (Q 1) ≅ ideal b) (i j : ℕ) :
    RestrictionSequence (S i j) (S i (j + 1)) (R (cutModule b) i (j + 1)) := by
  apply twistGrid_column_sequence L O hO F M W G j
  let e := lineTwist_succ_cancel M W G (unit X) j hW ≪≫ lineTwist_unit M W G hW j
  have hs := (closed_ideal_sequence b).transport hb (Iso.refl _) (Iso.refl _)
  exact (positive_power_sequence M W G hW hs (j + 1)).transport e.symm
    (lineTwist_unit M W G hW (j + 1)).symm (Iso.refl _)

variable {K : Type} [Field K] {q : X ⟶ Spec (CommRingCat.of K)}

include hO hW in
/-- An original negative point cut yields every XX sequence. -/
theorem mixedTwist_negative_point {A : X.Modules} {C : SurfacePointCut q}
    (s : RestrictionSequence (homSheaf X (P 1) A) A (pointSheaf C)) (i j : ℕ) :
    RestrictionSequence (R A (i + 1) j) (R A i j) (pointSheaf C) := by
  apply negativeTwist_step_point L O hO F
  exact (positive_power_point_sequence M W G hW s j).transport
    (internalHomSwapIso (P 1) (lineDual (Q j)) A) (Iso.refl _) (Iso.refl _)

include hO hW in
/-- An original negative point cut for M yields every XY or YY sequence.
The same finite scheme, with all its multiplicities, occurs throughout. -/
theorem mixedTwist_positive_point {A : X.Modules} {C : SurfacePointCut q}
    (s : RestrictionSequence (homSheaf X (Q 1) A) A (pointSheaf C)) (i j : ℕ) :
    RestrictionSequence (R A i j) (R A i (j + 1)) (pointSheaf C) := by
  apply negative_power_point_sequence L O hO F
  exact (positive_power_point_sequence M W G hW s (j + 1)).transport
    (lineTwist_succ_cancel M W G A j hW).symm (Iso.refl _) (Iso.refl _)

end WP.NefFoundations.NativeCuts
