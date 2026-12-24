import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierTransportFactors
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapAdapted

/-! An adapted determinant comparison from the two blocks of transported columns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic Coefficients TopologicalSpace

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

namespace Transport

variable {F h G k} (a : Transport F h G k) (x : Chart F h) (y : Chart G k)

local notation "v₀" => target a x y
local notation "P" => coverOf F
local notation "Q" => coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)
local notation "D₀" => Chart.coefficientRing v₀

theorem adapted_of_values [Nontrivial D] {d r s : ℕ}
    (u : SectionBasis (old G k) d r) {w : SectionBasis (old G k) d s}
    (z : SectionBasis G d (r + d)) (b : y.Extension w)
    (hz : ∀ j, z.val (Fin.castAdd d j) = extend G k (u.val j))
    (hc : letI := (v₀).algebra
          ∀ j : Fin d, (v₀).readJet d (z.val (Fin.natAdd r j)) =
            Jets.mk (R := D) (v₀).t d
              (((a.w x y : D₀) ^ d) * ((v₀).t * (a.u x y)) ^ j.val)) :
    Jets.Adapted (Iso.refl (old G k)) (Iso.refl G) (a.p x y) (a.q x y) u w z b.frame :=
  letI := (v₀).algebra
  Jets.of_refl (x := u) (y := w) (z := z) (v := b.frame)
    (v₀).t (v₀).evaluation (v₀).regular (a.zero x y) (a.u x y) (a.w x y)
    (extend G k) ((v₀).readJet d)
    b.old_val hz (fun j => (v₀).vanishing d (w.mem j))
    (y.smaller_jet b (a.right x y) (a.contains x y)) hc

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
