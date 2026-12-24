import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierTransportFactors

/-! The actual conormal map sends a parameter to its computed linear factor. -/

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

open Sections WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

theorem conormal_factor (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R))
    (he : last G ≫ a.f = t ≫ last F) :
    y.psiRead
        (send t (conormalMap (last F) (last G) a.f t he) (U := ⊤) (V := ⊤) le_rfl
          (x.psiRead.symm 1)) =
      (a.p x y : D) := by
  let h₁ := a.left x y
  let h₂ := a.contains x y
  let β := beta (last F) (last G) a.f t he
  let s := send a.f β h₁ x.generator
  have hs : (show Γ(G.prestable.curve,(a.overlap x y).val) from
      (inclusion (last G)).app _ s) =
      (v).t * (a.u x y).val := by
    have hq := ideal_value (last F) (last G) a.f t he h₁ x.generator
    exact hq.trans ((congrArg (a.f.appLE _ _ h₁) x.generator_value).trans
      (a.parameter x y).choose_spec)
  rw [← x.generator_read, conormal_value (last F) (last G) a.f t he h₁ x.generator
    x.contains.ge h₂.ge]
  exact y.read_section (a.right x y) h₂.ge s (a.u x y).val hs

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
