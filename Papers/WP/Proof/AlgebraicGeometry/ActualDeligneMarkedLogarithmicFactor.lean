import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedLogarithmicGenerator

/-! The actual restriction map gives the logarithmic factor of the determinant. -/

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

theorem log_factor (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R))
    (he : last G ≫ a.f = t ≫ last F) :
    y.logRead
        (send t (induced (last F) (last G) a.f t he a.now.hom) (U := ⊤) (V := ⊤) le_rfl
          (x.logRead.symm 1)) =
      (a.q x y : D) := by
  let h₁ := a.left x y
  let h₂ := a.contains x y
  rw [← x.logGenerator_read, induced_value (last F) (last G) a.f t he h₁ a.now.hom
    x.contains.ge h₂.ge]
  let s := imageOf a.f a.now h₁ x.logGenerator
  have hs := image_read P A a.f a.now (C F).covers Q B x.hj h₁ (v).hj x.logGenerator
  unfold Chart.logGenerator at hs
  rw [LinearEquiv.apply_symm_apply, map_one (a.f.appLE _ _ h₁).hom, mul_one] at hs
  exact (evaluate_image Q B (C G).covers (last G) (v).hj h₂.ge s).trans
    (congrArg (actualMarkedOpenEvaluation (last G) (v).U.val h₂.ge) hs)

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
