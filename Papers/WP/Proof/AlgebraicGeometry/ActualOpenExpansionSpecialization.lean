import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionValuative

/-! Specialization of a section to an old mark is detected on the original curve. -/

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



variable {T : Scheme.{0}} (u : T ⟶ S)
local notation "j" => pullback.fst p u
local notation "π₁" => pullback.snd p u

theorem specializes (a : T ⟶ pullback p u) (ha : a ≫ π₁ = 𝟙 T)
    (i : Fin n) (y : T) (hy : j (a y) = F.prestable.marks i (u y)) :
    a y = (cartesianStableFamily F u).prestable.marks i y := by
  let r := F.prestable.marks i
  let s := (cartesianStableFamily F u).prestable.marks i
  let l := pullback.fst j r
  let m := pullback.snd j r
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := j) (g := r) (a y) (u y) hy
  have hl : l ≫ π₁ ≫ u = m := by
    rw [← pullback.condition, ← Category.assoc, show l ≫ j = m ≫ r from pullback.condition,
      Category.assoc, show r ≫ p = 𝟙 _ from F.prestable.section_eq i, Category.comp_id]
  have he : (l ≫ π₁) ≫ s = l := by
    apply pullback.hom_ext
    · rw [Category.assoc, show s ≫ j = u ≫ r from cartesianMarks_fst p u _ F.prestable.section_eq i,
        ← Category.assoc, Category.assoc l π₁, hl]
      exact pullback.condition.symm
    · rw [Category.assoc, show s ≫ π₁ = 𝟙 _ from (cartesianStableFamily F u).prestable.section_eq i,
        Category.comp_id]
  have hx : π₁ (a y) = y := congrArg (fun g : T ⟶ T => g y) ha
  change l z = a y at hz
  change a y = s y
  have hh : s (π₁ (l z)) = l z := congrArg (fun g => g z) he
  rwa [hz, hx, eq_comm] at hh

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
