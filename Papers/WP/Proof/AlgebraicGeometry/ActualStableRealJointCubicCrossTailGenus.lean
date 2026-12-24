import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapAcross
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossVertical

/-! Two reduced closed components with the same image have equal genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

private theorem point_fibre (F : StableMarkedCurveFamily K g n) :
    PrestableFieldFibre F.prestable.projection g := by
  let p := F.prestable.projection
  let f := pullback.fst p (𝟙 K)
  have hf : f ≫ p = pullback.snd p (𝟙 _) := by rw [pullback.condition,Category.comp_id]
  have he : inv f ≫ pullback.snd p (𝟙 _) = p := by rw [← hf,IsIso.inv_hom_id_assoc]
  exact prestableFieldFibre_of_iso (F.prestable.geometricFibres ℂ (𝟙 _)) (asIso f).symm he

theorem component_genus {g' m : ℕ} (F : StableMarkedCurveFamily K g n)
    (D : StableMarkedCurveFamily K g' m) {Z : Scheme.{0}} (q : Z ⟶ K)
    (i : F.prestable.curve ⟶ Z) (j : D.prestable.curve ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ q = F.prestable.projection) (hj : j ≫ q = D.prestable.projection)
    (h : Set.range i = Set.range j) : g = g' := by
  let _ := chart_reduced F
  let _ := chart_reduced D
  let _ : Surjective (pullback.fst i j) := by
    constructor
    intro x
    obtain ⟨y,hy⟩ := (h.le (Set.mem_range_self x))
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback i j) x y hy.symm
    exact ⟨z,hz⟩
  let _ : Surjective (pullback.snd i j) := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := (h.ge (Set.mem_range_self y))
    obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback i j) x y hx
    exact ⟨z,hz⟩
  let _ : IsIso (pullback.fst i j) := isIso_of_isClosedImmersion_of_surjective _
  let _ : IsIso (pullback.snd i j) := isIso_of_isClosedImmersion_of_surjective _
  let e := (asIso (pullback.fst i j)).symm ≪≫ asIso (pullback.snd i j)
  have he : e.hom ≫ D.prestable.projection = F.prestable.projection := by
    change (inv (pullback.fst i j) ≫ pullback.snd i j) ≫ _ = _
    rw [← hj,← Category.assoc,Category.assoc _ (pullback.snd i j),← pullback.condition,
      IsIso.inv_hom_id_assoc,hi]
  exact (point_fibre F).genus.symm.trans (prestableFieldFibre_of_iso (point_fibre D) e he).genus

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
