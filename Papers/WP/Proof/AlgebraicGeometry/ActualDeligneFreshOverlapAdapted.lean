import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapUnits
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetLogarithmicComparison

/-! Realizing the determinant comparison hypotheses by the actual section charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne


namespace Jets

open ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n d r s : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}

theorem of_refl [Nontrivial R]
    {x : SectionBasis F d r} {y : SectionBasis F d s}
    {z : SectionBasis H d (r + d)} {v : SectionBasis H d (s + d)}
    {A : Type} [CommRing A] [Algebra R A] (t : A) (ε : A →ₐ[R] R)
    (ht : IsLeftRegular t) (hε : ε t = 0)
    (u w : Aˣ)
    (i : ringOf F →ₐ[R] ringOf H) (L : ringOf H →ₗ[R] Q t d)
    (hy : ∀ j, v.val (Fin.castAdd d j) = i (y.val j))
    (hx : ∀ j, z.val (Fin.castAdd d j) = i (x.val j))
    (hz : ∀ j : Fin s, L (i (y.val j)) = 0)
    (hk : ∀ j : Fin d, L (v.val (Fin.natAdd s j)) = mk (R := R) t d (t ^ j.val))
    (hf : ∀ j : Fin d, L (z.val (Fin.natAdd r j)) =
      mk (R := R) t d ((w : A) ^ d * (t * u) ^ j.val)) :
    Adapted (Iso.refl F) (Iso.refl H)
      (Units.map ε.toMonoidHom u) (Units.map ε.toMonoidHom w) x y z v := by
  obtain rfl := x.length_eq y (Iso.refl F)
  refine Adapted.ofChart t ε ht hε u w rfl rfl i.toLinearMap L
    (fun j => (hy j).symm) ?_ ?_ hk ?_
  · intro j
    rw [forward_id, forward_id]
    exact (hx j).symm
  · intro j
    rw [hy]
    exact hz j
  · intro j
    rw [forward_id]
    exact hf j

end Jets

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

namespace Common

variable {c e : Chart F h} (m : c.Common e)

theorem adapted [Nontrivial R] {d r s : ℕ}
    {x : SectionBasis (old F h) d r} {y : SectionBasis (old F h) d s}
    (z : c.Extension x) (v : e.Extension y) :
    Jets.Adapted (Iso.refl (old F h)) (Iso.refl F) m.p m.q x y z.frame v.frame :=
  letI := m.target.algebra
  Jets.of_refl (x := x) (y := y) (z := z.frame) (v := v.frame)
    m.target.t m.target.evaluation m.target.regular m.zero
    m.u (c.frameChange m.target m.left) (extend F h) (m.target.readJet d)
    v.old_val z.old_val (fun j => m.target.vanishing d (y.mem j))
    (e.smaller_jet v m.right m.contained)
    (c.shifted m.target m.left z m.u m.equation)

end Common

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
