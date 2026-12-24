import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoJet
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetLogarithmicComparison

/-! The two determinant filtrations match on every actual family isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne


namespace Jets

open ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n d r s : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}

theorem of_forward [Nontrivial R] (a : F ≅ G) (b : H ≅ J)
    {x : SectionBasis F d r} {y : SectionBasis G d s}
    {z : SectionBasis H d (r + d)} {v : SectionBasis J d (s + d)}
    {A : Type} [CommRing A] [Algebra R A] (t : A) (ε : A →ₐ[R] R)
    (ht : IsLeftRegular t) (hε : ε t = 0)
    (u w : Aˣ)
    (i : ringOf G →ₐ[R] ringOf J) (L : ringOf J →ₗ[R] Q t d)
    (hy : ∀ j, v.val (Fin.castAdd d j) = i (y.val j))
    (hx : ∀ j, i (forward a (x.val j)) = forward b (z.val (Fin.castAdd d j)))
    (hz : ∀ j : Fin s, L (i (y.val j)) = 0)
    (hk : ∀ j : Fin d, L (v.val (Fin.natAdd s j)) = mk (R := R) t d (t ^ j.val))
    (hf : ∀ j : Fin d, L (forward b (z.val (Fin.natAdd r j))) =
      mk (R := R) t d ((w : A) ^ d * (t * u) ^ j.val)) :
    Adapted a b
      (Units.map ε.toMonoidHom u) (Units.map ε.toMonoidHom w) x y z v := by
  obtain rfl := x.length_eq y a
  refine Adapted.ofChart t ε ht hε u w rfl rfl i.toLinearMap L
    (fun j => (hy j).symm) hx ?_ hk hf
  intro j
  rw [hy]
  exact hz j

end Jets

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (e : F ≅ G)

open ArbitraryLogarithmic

variable (x : Chart F h) (y : Chart G k)

local notation "a₀" => alongIso h k e
local notation "v₀" => Transport.target a₀ x y

theorem iso_adapted [Nontrivial R] {d r s : ℕ}
    {u : SectionBasis (old F h) d r} {w : SectionBasis (old G k) d s}
    (z : x.Extension u) (v : y.Extension w) :
    Jets.Adapted (oldIso h k e) e ((a₀).p x y) ((a₀).q x y) u w z.frame v.frame :=
  letI := (v₀).algebra
  Jets.of_forward (oldIso h k e) e (x := u) (y := w) (z := z.frame) (v := v.frame)
    (v₀).t (v₀).evaluation (v₀).regular ((a₀).zero x y)
    ((a₀).u x y) ((a₀).w x y) (extend G k) ((v₀).readJet d)
    v.old_val
    (fun j => (extend_forward h k e (u.val j)).trans (congrArg (forward e) (z.old_val j).symm))
    (fun j => (v₀).vanishing d (w.mem j))
    (y.smaller_jet v ((a₀).right x y) ((a₀).contains x y))
    (forward_jet h k e x y z)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
