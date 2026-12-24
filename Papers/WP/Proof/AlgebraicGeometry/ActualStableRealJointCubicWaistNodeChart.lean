import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchTotalChart

/-! A chart of the total space at a mark, allowing singularities elsewhere in its fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Tail SepTree.Cutting
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {j : Index Y} {x : Model d}

local notation "Y₀" => Pieces.family P j
local notation "X" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "C" => FramedChart.coordinates (P j)

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

theorem Patch.marked_total_chart (hx : x ∈ (P j).coordinates.domain) (t : Fin n) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ X) (_ : IsOpenImmersion u)
      (A : LocalChart (u ≫ pr ≫ (Y₀).ground) (d + 1)) (w : Model (d + 1)),
      w ∈ A.domain ∧ A.point w ≫ u = (C).point x ≫ (mark) t := by
  let L := (Y₀).family.prestable.smoothMarks t
  let _ := L.open_j
  let _ := L.smooth
  let _ := RationalGluing.smooth_open_dimension (Y₀).family L.j
  let _ := Patch.ground_dimension (P := P) (j := j)
  let a := (C).point x ≫ L.sectionLift
  have ha : a ≫ L.j = (C).point x ≫ (mark) t := by
    rw [show a = _ from rfl,Category.assoc,L.factor]
  let p := (L.j ≫ pr) ≫ (Y₀).ground
  have hd : SmoothOfRelativeDimension (d + 1) p := by
    rw [Nat.add_comm]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + d) ((L.j ≫ pr) ≫ (Y₀).ground))
  obtain ⟨U,hU,u,hu,f,hf,b,hb,hf'⟩ := smooth_coordinate (d := d + 1) p a
  have hq : ((C).point x ≫ (mark) t) ≫ pr = (C).point x := by
    rw [Category.assoc,(Y₀).family.prestable.section_eq]
    exact Category.comp_id _
  have he : b ≫ u ≫ p = 𝟙 _ := by
    rw [← Category.assoc,hb,show p = (L.j ≫ pr) ≫ (Y₀).ground from rfl,
      ← Category.assoc,← Category.assoc,ha,hq]
    exact (C).ground_eq hx
  have hf₀ : f ≫ scalar (d + 1) = (u ≫ L.j) ≫ pr ≫ (Y₀).ground := by
    rw [hf',Category.assoc]
    exact congrArg (u ≫ ·) (Category.assoc _ _ _)
  obtain ⟨A,_,h₁,h₂⟩ := LocalChart.exists_at hf₀ (by
    rw [← hf₀,hf']
    exact he : b ≫ (u ≫ L.j) ≫ pr ≫ (Y₀).ground = 𝟙 _)
  exact ⟨_,hU,u ≫ L.j,inferInstance,A,A.read b,h₁,by rw [h₂,← Category.assoc,hb,ha]⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
