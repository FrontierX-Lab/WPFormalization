import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickComponent

/-! A collapsed regular point away from the marks cannot share all of their components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback



open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open Fibre
local notation "o" => IsLocalRing.closedPoint ℂ


variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n}
    (B : Lift hr F) (p : Point B.source.prestable.curve)
    (hs : SmoothAt B.source.prestable.projection (p o))

theorem centre_closed : IsClosedImmersion B.point := by
  let _ := F.prestable.proper
  have : IsClosedImmersion (B.point ≫ F.prestable.projection) := by
    rw [B.section_eq]
    infer_instance
  exact IsClosedImmersion.of_comp _ F.prestable.projection

include hs in
theorem collapsed_not_all (hn : 1 < n) (ha : p ≠ B.source.prestable.marks 0)
    (he : p ≫ B.contract = B.point)
    (hi : ∀ j, B.source.prestable.marks j o ∈ irreducibleComponent (p o)) : False := by
  let _ := B.source.prestable.proper
  let _ := centre_closed B
  rcases B.point_line with H|⟨j,H⟩
  · have h := he.trans (Category.id_comp _).symm
    let a := H.lift p (𝟙 _) h
    have ht : a ≫ 𝟙 _ = 𝟙 _ := H.lift_snd _ _ _
    rw [Category.comp_id] at ht
    have hm : a ≫ B.source.prestable.marks 0 = p := H.lift_fst _ _ _
    rw [ht,Category.id_comp] at hm
    exact ha hm.symm
  have : IsClosedImmersion j := MorphismProperty.of_isPullback H.flip (centre_closed B)
  have ht := line_component j (B.A.family.prestable.geometricFibres ℂ B.x).dimension
    (nontrivial_line j)
  have hp : p o ∈ Set.range j :=
    (Bridge.fibre_range H _).mp ⟨o,congrArg (fun f : k ⟶ F.prestable.curve => f o) he.symm⟩
  have hc := ht.2 isIrreducible_irreducibleComponent
    (smooth_contains _ _ hs ht.1.2 hp)
  have hm (i : Fin n) : F.prestable.marks i o = B.point o := by
    obtain ⟨z,hz⟩ := (Bridge.fibre_range H _).mpr (hc (hi i.succ))
    rw [Subsingleton.elim z o] at hz
    rw [← B.marks]
    exact hz.symm
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  exact Set.disjoint_left.mp (F.prestable.disjoint (show a ≠ b by simp [a,b]))
    ⟨o,hm a⟩ ⟨o,hm b⟩

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
