import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueFunctorialValue
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueBaseChange

/-! Residue normalizers on arbitrary marked families change by the logarithmic factor. -/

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

local notation "v" => target a x y
local notation "P" => coverOf F
local notation "Q" => coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)
local notation "D₀" => Chart.coefficientRing v

open Sections

theorem scale_transport (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R))
    (he : last G ≫ a.f = t ≫ last F) (hr : a.PreservesResidue t he) :
    (a.q x y : D) * Spec.preimage t (x.scale : R) = (y.scale : D) := by
  let b := induced (last F) (last G) a.f t he a.now.hom
  let z := x.logRead.symm 1
  let w := send t b (U := ⊤) (V := ⊤) le_rfl z
  let α := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
  let β := (Scheme.ΓSpecIso (CommRingCat.of D)).hom
  have hx : x.logRead z = (x.scale : R) * α ((residueUnit F h).hom.app ⊤ z) :=
    evaluate_residue P A (C F).covers (last F) (residueUnit F h)
      (x.contains.ge.trans ((last F).preimage_mono x.hj)) z
  have hy : y.logRead w = (y.scale : D) * β ((residueUnit G k).hom.app ⊤ w) :=
    evaluate_residue Q B (C G).covers (last G) (residueUnit G k)
      (y.contains.ge.trans ((last G).preimage_mono y.hj)) w
  have hz := maps_value t b (residueUnit F h).hom (residueUnit G k).hom hr z
  have hq : y.logRead w = (a.q x y : D) := a.log_factor x y t he
  have hu : x.logRead z = 1 := x.logRead.apply_symm_apply _
  rw [hq, hz] at hy
  rw [hy, mul_assoc, ← map_mul, mul_comm _ (x.scale : R), ← hx, hu, map_one, mul_one]

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
