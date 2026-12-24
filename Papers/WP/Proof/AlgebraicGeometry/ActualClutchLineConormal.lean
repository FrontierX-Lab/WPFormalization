import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLineFibreLift
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchConormalOverOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchConstantConormal
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure

/-! The conormal comparison to a contracted line is invertible at its marks. -/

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

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

set_option maxHeartbeats 1400000 in
-- Compare the original mark by ordinary base change followed by the fibre embedding.
theorem line_mark_conormal [IsAlgClosed K] [CharZero K]
    (A : StableMarkedCurveFamily S g n) (i : Fin n) (x : pt K ⟶ S)
    (j : L ⟶ A.prestable.curve) (v : pt K ⟶ L) (hv : v ≫ j = x ≫ A.prestable.marks i)
    (l : L ⟶ pullback A.prestable.projection x) [IsClosedImmersion l]
    (hr : l ≫ pullback.fst A.prestable.projection x = j)
    (hne : ¬ (Set.range l).Subsingleton)
    (hl : v ≫ l = (cartesianStableFamily A x).prestable.marks i) :
    IsIso (conormalMap (A.prestable.marks i) v j x hv) := by
  let G := cartesianStableFamily A x
  let _ : IsReduced G.prestable.curve := actualPointedPrestableGeometricFibre_isReduced
    A.prestable x
  let _ : IsNoetherian G.prestable.curve := actualPointedPrestableGeometricFibre_isNoetherian
    A.prestable x
  let _ := stableMarked_section_isClosedImmersion G i
  let _ : IsClosedImmersion v := by
    have _ : IsClosedImmersion (v ≫ l) := by
      rw [hl]
      exact stableMarked_section_isClosedImmersion G i
    exact IsClosedImmersion.of_comp v l
  obtain ⟨B,hB,hm⟩ := marked_line_open G i l (A.prestable.geometricFibres K x).dimension hne v hl
  refine conormal_composite_iso _ (G.prestable.marks i) v
    (pullback.fst A.prestable.projection x) x
    (cartesianMarks_fst _ _ A.prestable.marks A.prestable.section_eq i)
    l (hl.trans (Category.id_comp _).symm) j hv hr
    (stableMarkedCotangent_baseChangeMap_isIso A x i) ?_
  exact conormal_over_open v (G.prestable.marks i) l hl B (𝟙 _) hm

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
