import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteBranchedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedClosedCoverDescent

/-! The branch target itself is a stable genus-zero family with ordered markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

namespace Boundary

variable (B : Boundary K) (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ))

/-- The stable three-marked line, on the literal field-valued target. -/
private def three (z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ)) :
    StableMarkedCurveFamily k 0 3 :=
  stableMarkedCurveFamilyOfMarkedIso
    (cartesianStableFamily (complexTrinionStableFamily (𝟙 (Spec (CommRingCat.of ℂ)))) z)
    π (complexTrinionProjectiveMarks K)
    (complexTrinionGeometricFibreMarkedIso (𝟙 (Spec (CommRingCat.of ℂ))) K z)

/-- The projection of the original marked line is prestable for any number of disjoint marks. -/
def prestable : PointedPrestableFamily k 0 B.size where
  curve := L
  projection := π
  proper := (three y).prestable.proper
  flat := (three y).prestable.flat
  lfp := (three y).prestable.lfp
  connected := (three y).prestable.connected
  reduced := (three y).prestable.reduced
  geometricFibres := (three y).prestable.geometricFibres
  marks := B.marks
  section_eq := B.ground
  disjoint := B.disjoint
  smoothMarks i := {
    U := L
    j := 𝟙 _
    sectionLift := B.marks i
    factor := Category.comp_id _
    smooth := by rw [Category.id_comp]; exact originalProjectiveLine_smooth K }

variable [IsAlgClosed K]

private theorem select (i : Fin 3) : ∃ j, B.marks j = (three y).prestable.marks i := by
  let : IsProper π := (three y).prestable.proper
  have hx : (three y).prestable.marks i (closedPoint K) ∉ B.complement := by
    change complexTrinionProjectiveMarks K i (closedPoint K) ∉ B.complement
    fin_cases i
    · exact B.anchors 0
    · exact B.anchors 2
    · exact B.anchors 1
  have hm : (three y).prestable.marks i (closedPoint K) ∈ (B.complement : Set L)ᶜ := hx
  rw [B.support] at hm
  obtain ⟨j,hj⟩ := hm
  exact ⟨j, ext_of_apply_closedPoint_eq π (B.ground j) ((three y).prestable.section_eq i) hj⟩

set_option maxHeartbeats 1200000 in
-- In every field fibre restrict automorphisms to the retained three standard marks.
/-- The branch-labelled target is an actual stable marked family over the original field. -/
def family : StableMarkedCurveFamily k 0 B.size where
  prestable := B.prestable y
  stable := by
    intro E hE hAlg u
    let v := fibreMarks (B.prestable y) u
    let w := fibreMarks (three y).prestable u
    let q := pullback.snd π u
    choose j hj using B.select y
    have he (i : Fin 3) : v (j i) = w i := by
      apply pullback.hom_ext
      · change cartesianMarks π u B.marks B.ground (j i) ≫ pullback.fst π u =
          cartesianMarks π u (three y).prestable.marks (three y).prestable.section_eq i ≫
            pullback.fst π u
        rw [cartesianMarks_fst, cartesianMarks_fst, hj]
      · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    let r : MarkedFamilyIso q q v v → MarkedFamilyIso q q w w := fun a =>
      ⟨a.iso, a.hom_over, fun i => by rw [← he i]; exact a.marks _⟩
    let : Finite (MarkedFamilyIso q q w w) := (three y).stable E u
    exact Finite.of_injective r (fun _ _ h => MarkedFamilyIso.ext_iso (congrArg
      (fun z : MarkedFamilyIso q q w w => z.iso) h))

theorem family_projection : (B.family y).prestable.projection = π := rfl

theorem family_marks : (B.family y).prestable.marks = B.marks := rfl

end Boundary

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
