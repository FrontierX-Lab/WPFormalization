import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedIdealChange

/-! The actual cotangent frame and its transition in a Cartier parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open WP.AlgebraicGeometry.CurveGenus
open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

namespace Chart

variable {F h} (c : Chart F h)

open ConormalFrame

local notation "S" => Spec (CommRingCat.of R)
local notation "Ψ" => markedCotangent F (Fin.last n)
local notation "res" => openCoefficientRestriction

def psiFrame : Γ(Ψ,⊤) ≃ₗ[Γ(S,⊤)] Γ(S,⊤) :=
  let f := (last F).appLE c.U.val ⊤ c.contains.ge
  (along (opens F) (frames F) (covers F) (last F) (Iso.refl Ψ)
    (i := index c) c.contains.ge).trans
      (LinearEquiv.smulOfUnit (Units.map f.hom.toMonoidHom (atMark c).a))

def psiRead : Γ(Ψ,⊤) ≃ R :=
  c.psiFrame.toEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv

theorem psiRead_eq (z : Γ(Ψ,⊤)) :
    c.psiRead z = actualMarkedOpenEvaluation (last F) c.U.val c.contains.ge (atMark c).a *
      evaluate (opens F) (frames F) (covers F) (last F) (Iso.refl Ψ)
        (i := index c) c.contains.ge z :=
  map_mul (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom _ _

namespace Common

variable {c e : Chart F h} (m : c.Common e)

theorem psi_transition (z : Γ(Ψ,⊤)) : e.psiRead z = (m.p : R) * c.psiRead z := by
  let k : m.W.val ≤ c.U.val := m.left
  let l : m.W.val ≤ e.U.val := m.right
  let f := actualMarkedOpenEvaluation (last F) m.W.val m.contained.ge
  have he : evaluate (opens F) (frames F) (covers F) (last F) (Iso.refl Ψ)
      (i := index e) e.contains.ge z = f m.ratio.val *
        evaluate (opens F) (frames F) (covers F) (last F) (Iso.refl Ψ)
          (i := index c) c.contains.ge z :=
    evaluate_change (opens F) (frames F) (covers F) (last F) (Iso.refl Ψ)
      (i := index e) (j := index c) l k m.contained.ge z
  have hr := congrArg f m.ratio_eq
  unfold f at hr
  rw [map_mul, map_mul, evaluation_restrict, evaluation_restrict] at hr
  rw [psiRead_eq, psiRead_eq, he, ← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) hr

end Common

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
