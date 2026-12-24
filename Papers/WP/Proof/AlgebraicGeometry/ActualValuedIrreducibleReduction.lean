import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOrderedLineReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBoundaryIso
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedStableLineExtensions

/-! Stable reduction of an irreducible marked rational curve, with all labels retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace WP.Geometry.ComponentStability
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)


variable [IsAlgClosed K] {n : ℕ}

open SepTree.Cutting

variable (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    [Algebra V K] [IsFractionRing V K]

local notation "η" => Spec.algebraMap V K
local notation "S" => Spec (CommRingCat.of V)

theorem line_extends (s : Fin n → (k ⟶ L)) (hn : 3 ≤ n) (hs : ∀ i, s i ≫ π = 𝟙 _)
    (hdisj : _root_.Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    Extends V K n L π s := by
  refine extend_line V (fun B => ?_) s hn hs hdisj
  obtain ⟨E, u, hu, hw⟩ := B.stable_extension V (η ≫ Spec.algebraMap ℂ V)
  exact ⟨E, u, hu, B.ground, hw⟩

omit [IsAlgClosed K] [IsDomain V] [ValuationRing V] [Algebra ℂ V] [IsFractionRing V K] in
theorem extension_of_extends (F : StableMarkedCurveFamily k 0 n)
    (h : Extends V K n _ F.prestable.projection F.prestable.marks) :
    ∃ E : StableMarkedCurveFamily S 0 n, Nonempty (F ⟶ cartesianStableFamily E η) := by
  obtain ⟨E,u,hu,hs,hw⟩ := h
  refine ⟨E, ⟨⟨hu.isoPullback, hu.isoPullback_hom_snd, fun i => ?_⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hu.isoPullback_hom_fst, hw]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, hu.isoPullback_hom_snd, hs]
    exact (pullback.lift_snd _ _ _).symm

theorem irreducible_reduction (hn : 3 ≤ n) (F : StableMarkedCurveFamily k 0 n)
    [IrreducibleSpace ↥F.prestable.curve] :
    ∃ E : StableMarkedCurveFamily S 0 n, Nonempty (F ⟶ cartesianStableFamily E η) := by
  let y := η ≫ Spec.algebraMap ℂ V
  obtain ⟨B, e, ⟨w⟩⟩ := boundary_iso hn y F
  subst n
  obtain ⟨E, ⟨v⟩⟩ := extension_of_extends V (B.family y)
    (line_extends V B.marks B.stable B.ground B.disjoint)
  exact ⟨E, ⟨w ≫ v⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
