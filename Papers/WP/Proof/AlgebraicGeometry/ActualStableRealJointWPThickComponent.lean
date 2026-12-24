import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPair

/-! A smooth point lies on a unique irreducible component. -/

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
open Fibre TopologicalSpace
local notation "o" => IsLocalRing.closedPoint ℂ


theorem smooth_contains {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
    (q : X ⟶ k) [IsProper q] (x : X) (hx : SmoothAt q x)
    {T : Set X} (ht : IsPreirreducible T) (hm : x ∈ T) :
    T ⊆ irreducibleComponent x := by
  let _ : Finite (IrreducibleComponent X) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let V : IrreducibleComponent X := ⟨_,irreducibleComponent_mem_irreducibleComponents x⟩
  obtain ⟨Y,hY,he⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible T
    ⟨⟨x,hm⟩,ht⟩
  let U : IrreducibleComponent X := ⟨Y,hY⟩
  have hV := smooth_single_component q V x mem_irreducibleComponent hx
  have hu : U = V := by
    by_contra hn
    exact (mem_actualSingleComponentOpen_iff V x).mp hV U hn (he hm)
  exact he.trans (show U.val ⊆ V.val from (congrArg Subtype.val hu).le)

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n}
    (B : Lift hr F) (p : Point B.source.prestable.curve)

theorem shares_mark (hs : SmoothAt B.source.prestable.projection (p o))
    (he : p ≫ B.contract = B.point) :
    B.source.prestable.marks 0 o ∈ irreducibleComponent (p o) := by
  let _ := B.source.prestable.proper
  rcases B.point_line with H|⟨j,H⟩
  · obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback H (p o) (o)
      (congrArg (fun f : Point F.prestable.curve => f o) he)
    rw [Subsingleton.elim z (o)] at hz
    rw [hz]
    exact mem_irreducibleComponent
  have ht : ∀ a : Point B.source.prestable.curve, a ≫ B.contract = B.point →
      a o ∈ Set.range j := by
    intro a ha
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback H (a o) (o)
      (congrArg (fun f : Point F.prestable.curve => f o) ha)
    exact ⟨z,hz⟩
  have hi : IsPreirreducible (Set.range j) := by
    let _ := WP.Geometry.ProjectiveLineGeometry.projectiveLine_irreducible ℂ
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image j j.continuous.continuousOn
  exact smooth_contains B.source.prestable.projection (p o) hs hi (ht p he) (ht _ rfl)

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
