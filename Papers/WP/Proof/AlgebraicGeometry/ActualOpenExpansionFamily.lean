import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionStable
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalExtraMarkedFamily

/-! A stable family on the complement of the existing marked sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

open FreshMark
local notation "p" => F.prestable.projection
local notation "b" => base F
local notation "q" => pullback.snd p b

def data : SectionExpansion (parameter F) g n where
  F := (cartesianStableFamily F b).prestable
  point := diagonal F
  section_eq := diagonal_snd F

theorem apart (i : Fin n) :
    Disjoint (Set.range ((data F).F.marks i)) (Set.range (data F).point) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  let a := pullback.fst p b
  have he : a ((data F).point y) = point F y :=
    congrArg (fun z : parameter F ⟶ F.prestable.curve => z y) (diagonal_fst F)
  have hi : a ((data F).F.marks i x) = F.prestable.marks i (b x) :=
    congrArg (fun z : parameter F ⟶ F.prestable.curve => z x)
      (cartesianMarks_fst p b _ F.prestable.section_eq i)
  exact (mem_point_range F (point F y)).mp ⟨y, rfl⟩ i
    ⟨b x, hi.symm.trans ((congrArg a h.symm).trans he)⟩

variable [IsLocallyNoetherian S] [S.IsSeparated]

local instance proper : IsProper p := F.prestable.proper
local instance noeth : IsLocallyNoetherian F.prestable.curve :=
  LocallyOfFiniteType.isLocallyNoetherian p
local instance sep : F.prestable.curve.IsSeparated := by
  constructor
  have h : IsSeparated (p ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

local instance psep : (parameter F).IsSeparated := by
  constructor
  have h : IsSeparated (point F ≫ terminal.from F.prestable.curve) := inferInstance
  rwa [terminal.comp_from] at h

def expanded : StableMarkedCurveFamily (parameter F) g (n + 1) :=
  (data F).result (apart F) (cartesianStableFamily F b).stable

abbrev toCurve : (expanded F).prestable.curve ⟶ F.prestable.curve :=
  (data F).down ≫ pullback.fst p b

theorem square :
    toCurve F ≫ p = (expanded F).prestable.projection ≫ b := by
  rw [toCurve, Category.assoc, pullback.condition, ← Category.assoc]
  rfl

theorem initial (i : Fin n) :
    (expanded F).prestable.marks i.castSucc ≫ toCurve F = b ≫ F.prestable.marks i := by
  rw [toCurve, ← Category.assoc, show (expanded F).prestable.marks i.castSucc ≫
    (data F).down = (data F).F.marks i from (data F).prev_down (apart F) i]
  exact cartesianMarks_fst p b _ F.prestable.section_eq i

theorem final_point : (expanded F).prestable.marks (Fin.last n) ≫ toCurve F = point F := by
  rw [toCurve, show (expanded F).prestable.marks (Fin.last n) = (data F).mark from
    (data F).last (apart F), ← Category.assoc, (data F).contracts]
  exact diagonal_fst F

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
