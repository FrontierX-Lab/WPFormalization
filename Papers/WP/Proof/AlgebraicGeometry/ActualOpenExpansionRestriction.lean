import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjCartierOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal

/-! Restriction of the expansion to the smooth, unmarked locus. -/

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

local notation "a" => NodalFreshMark.base F
local notation "r" => pullback.snd p a
local notation "τ" => NodalFreshMark.diagonal F

abbrev inc : NodalFreshMark.parameter F ⟶ parameter F :=
  (F.prestable.curve.homOfLE
    (show NodalFreshMark.parameterOpen F ≤ parameterOpen F from inf_le_right))

theorem inc_point : inc F ≫ point F = NodalFreshMark.point F := by simp [inc, point]

theorem inc_base : inc F ≫ b = a := by
  rw [base, ← Category.assoc, inc_point]

def cart : pullback p a ⟶ pullback p b :=
  pullback.map p a p b (𝟙 _) (inc F) (𝟙 _) (by simp) (by rw [inc_base, Category.comp_id])

instance cart_open : IsOpenImmersion (cart F) := by unfold cart; infer_instance

theorem cart_fst : cart F ≫ pullback.fst p b = pullback.fst p a := by
  rw [cart, pullback.map, pullback.lift_fst, Category.comp_id]

theorem cart_snd : cart F ≫ q = r ≫ inc F := pullback.lift_snd _ _ _

theorem cart_mark : τ ≫ cart F = inc F ≫ diagonal F := by
  apply pullback.hom_ext
  · rw [Category.assoc, cart_fst, NodalFreshMark.diagonal_fst, Category.assoc,
      diagonal_fst, inc_point]
  · rw [Category.assoc, cart_snd, ← Category.assoc, NodalFreshMark.diagonal_snd,
      Category.id_comp, Category.assoc, diagonal_snd, Category.comp_id]

theorem cart_ideal : (τ).ker = (diagonal F).ker.comap (cart F) := by
  have H := BaseChange.sectionChart_isPullback q (diagonal F) (diagonal_snd F)
    r τ (NodalFreshMark.diagonal_snd F) (inc F) (cart F) (cart_snd F) (cart_mark F)
  let _ : IsClosedImmersion (diagonal F) := (data F).closed
  rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] proper noeth sep psep

theorem smooth_open_iso : IsIso (pullback.snd (data F).down (cart F)) := by
  let _ : IsLocallyNoetherian (pullback p b) := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : (pullback p b).IsSeparated := by
    constructor
    have h : IsSeparated (q ≫ terminal.from (parameter F)) := inferInstance
    rwa [terminal.comp_from] at h
  apply actualIdealDualProj_CartierOpen_isIso (diagonal F).ker (cart F)
  intro z
  rw [← cart_ideal]
  have hτ : (NodalFreshMark.family F).prestable.marks (Fin.last n) = τ := by
    apply pullback.hom_ext
    · exact (NodalFreshMark.new_mark F).trans (NodalFreshMark.diagonal_fst F).symm
    · exact ((NodalFreshMark.family F).prestable.section_eq _).trans
        (NodalFreshMark.diagonal_snd F).symm
  rw [← hτ]
  exact actualStableMarkedIdeal_effectiveCartier (NodalFreshMark.family F) (Fin.last n) z

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
