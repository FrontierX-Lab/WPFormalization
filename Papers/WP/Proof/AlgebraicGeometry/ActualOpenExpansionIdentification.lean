import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionSelected

/-! Identify the expanded curve at an arbitrary smooth test with the given marked family. -/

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

variable {T : Scheme.{0}} (G : StableMarkedCurveFamily T g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (u : T ⟶ S)
    (e : actualStableSelectedMarks Fin.castSuccEmb G hG ⟶ cartesianStableFamily F u)

local notation "x" => G.prestable.marks (Fin.last n)
local notation "j" => pullback.fst p u

variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] proper noeth sep psep

local notation "R" => expanded F
local notation "s" => SectionExpansion.projection (data F)
local notation "v" => toCurve F
variable (t : T ⟶ parameter F) (w : T ⟶ NodalFreshMark.parameter F)
    (hw : w ≫ inc F = t) (ht : t ≫ base F = u)
    (hx : t ≫ point F = G.prestable.marks (Fin.last n) ≫ e.iso.hom ≫
      pullback.fst F.prestable.projection u)

include hw ht hx in
theorem identify : Nonempty (G ⟶ cartesianStableFamily R t) := by
  have H := smooth_square F t w hw
  rw [ht] at H
  let z := e.iso ≪≫ H.isoPullback.symm
  have hh : z.hom ≫ pullback.snd s t = G.prestable.projection := by
    rw [show z.hom = e.iso.hom ≫ H.isoPullback.inv from rfl, Category.assoc,
      H.isoPullback_inv_snd]
    exact e.hom_over
  have move : z.hom ≫ pullback.fst s t ≫ v = e.iso.hom ≫ j := by
    rw [show z.hom = e.iso.hom ≫ H.isoPullback.inv from rfl, Category.assoc,
      H.isoPullback_inv_fst]
  refine ⟨⟨z, hh, ?_⟩⟩
  intro i
  apply H.hom_ext
  · have hi : (cartesianStableFamily R t).prestable.marks i ≫ pullback.fst s t =
        t ≫ (R).prestable.marks i := cartesianMarks_fst _ _ _ (R).prestable.section_eq i
    rw [Category.assoc, move, ← Category.assoc ((cartesianStableFamily R t).prestable.marks i),
      hi, Category.assoc t]
    induction i using Fin.lastCases with
    | last => rw [final_point, hx]
    | cast i =>
      rw [initial, ← Category.assoc t, ht, ← Category.assoc]
      exact (congrArg (· ≫ j) (e.marks i)).trans
        (cartesianMarks_fst _ _ _ F.prestable.section_eq i)
  · rw [Category.assoc, hh, G.prestable.section_eq]
    exact ((cartesianStableFamily R t).prestable.section_eq _).symm

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
