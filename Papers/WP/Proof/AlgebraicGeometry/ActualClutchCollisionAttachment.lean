import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAttachmentAvoidsMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAwayPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchResidualAway

/-! A collision identifies the source with two closed pieces meeting in the third point. -/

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

set_option maxHeartbeats 2100000 in
-- This compares the original pullback witnesses, both marked curves and their divisor.
theorem collision_attachment [IsAlgClosed K]
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (hr : 2 < 2 * g + n)
    (t : Fin n) (x : pt K ⟶ A.base)
    (hx : x ≫ A.family.prestable.marks 0 ≫ ((@system g n g n hr).obj A).c =
      x ≫ ((@system g n g n hr).obj A).old.prestable.marks t) :
    let D := (@system g n g n hr).obj A
    let G := cartesianStableFamily A.family x
    let F := cartesianStableFamily D.old x
    let c := fibreMap x D.c D.over_base
    ∃ (i : F.prestable.curve ⟶ G.prestable.curve) (j : L ⟶ G.prestable.curve)
      (u v b : pt K ⟶ L), i ≫ c = 𝟙 _ ∧ IsClosedImmersion i ∧ IsClosedImmersion j ∧
      IsPullback j π c (F.prestable.marks t) ∧ IsPullback (F.prestable.marks t) b i j ∧
      Set.range i ∪ Set.range j = Set.univ ∧ j ≫ G.prestable.projection = π ∧
      u ≫ π = 𝟙 _ ∧ v ≫ π = 𝟙 _ ∧ b ≫ π = 𝟙 _ ∧ u ≫ j = G.prestable.marks 0 ∧
      v ≫ j = G.prestable.marks t.succ ∧ u ≠ v ∧ u ≠ b ∧ v ≠ b := by
  intro D G F c
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero x
    (A.ground ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsReduced F.prestable.curve := actualPointedPrestableGeometricFibre_isReduced
    D.old.prestable x
  let _ : IsNoetherian F.prestable.curve := actualPointedPrestableGeometricFibre_isNoetherian
    D.old.prestable x
  let _ : IsReduced G.prestable.curve := actualPointedPrestableGeometricFibre_isReduced
    A.family.prestable x
  let _ : IsNoetherian G.prestable.curve := actualPointedPrestableGeometricFibre_isNoetherian
    A.family.prestable x
  let _ := F.prestable.proper
  let _ := G.prestable.proper
  let _ : IsProper c := by
    have _ : IsProper (c ≫ F.prestable.projection) := by
      change IsProper (fibreMap x D.c D.over_base ≫ pullback.snd D.old.prestable.projection x)
      rw [fibreMap_snd]
      exact G.prestable.proper
    exact IsProper.of_comp c F.prestable.projection
  let _ : Surjective c := MorphismProperty.of_isPullback
    (fibreMap_pullback x D.c D.over_base).flip D.onto
  have ho := D.fibre_away (system_away g n g n hr A) t x hx
  obtain ⟨i,hi,hi'⟩ := Away.section_at_mark F t c ho
  obtain ⟨k,u,v,H,hu,hv,huv,ha,hb⟩ := collision_line A hr t x hx
  obtain ⟨j,hj,hk,hπ⟩ := D.line_fibre t x k H
  have hs := D.fibre_line_square t x j hπ (by rw [hk]; exact H)
  obtain ⟨b,hb',hbi,hcover⟩ := ho.attach i hi j π hs
  have hm := line_fibre_mark A.family x j hπ 0 u hu (by rw [hk]; exact ha)
  have hn := line_fibre_mark A.family x j hπ t.succ v hv (by rw [hk]; exact hb)
  have hne := line_mark_nondegenerate G j t u v hm hn (IsLocalRing.closedPoint K)
  have he := avoids_attachment G (A.family.prestable.geometricFibres K x).dimension
    j hne i (F.prestable.marks t) b hbi (stable_mark_dense F t)
  exact ⟨i,j,u,v,b,hi,hi',hj,hs,hbi,hcover,hπ,hu,hv,hb',hm,hn,huv,he 0 u hm,
    he t.succ v hn⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
