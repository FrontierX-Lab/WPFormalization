import Papers.WP.Proof.External.Classical.ActualMixedEulerSlice

/-! The direct-image comparison for internal Hom is locally the identity
in a frame of the first argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

variable (f : T ⟶ W) (L : W.Modules) (N : T.Modules)

/-- Pull the source through a direct image by the adjunction counit. -/
def projectionMap :
    homSheaf W L ((Scheme.Modules.pushforward f).obj N) ⟶
      (Scheme.Modules.pushforward f).obj
        (homSheaf T ((Scheme.Modules.pullback f).obj L) N) :=
  coefficientMap f L _ ≫ (Scheme.Modules.pushforward f).map
    (twistMap _ ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N))

private theorem frame_map (e : L.over U ≅ (unit W).over U) (h : V ≤ U)
    {B C : W.Modules} (g : B ⟶ C) (s : HomSection W L B V) :
    frameCoefficientEquiv W L C e h ((twistMap L g).app V s) =
      g.app V (frameCoefficientEquiv W L B e h s) := by
  rw [twistMap_app]
  rfl

set_option maxHeartbeats 1100000 in
-- Identify the pulled coefficient followed by the counit with the right triangle.
theorem projectionMap_frame (e : L.over U ≅ (unit W).over U) (h : V ≤ U)
    (s : HomSection W L ((Scheme.Modules.pushforward f).obj N) V) :
    frameCoefficientEquiv T ((Scheme.Modules.pullback f).obj L) N (pulledFrame W L e f)
      ((Opens.map f.base).map (homOfLE h)).le ((projectionMap f L N).app V s) =
        frameCoefficientEquiv W L ((Scheme.Modules.pushforward f).obj N) e h s := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let B := (Scheme.Modules.pushforward f).obj N
  let z := frameCoefficientEquiv W L B e h s
  have hh : (adj.unit.app B ≫ (Scheme.Modules.pushforward f).map
      (adj.counit.app N)).app V z = z := by
    rw [show adj.unit.app B ≫ (Scheme.Modules.pushforward f).map (adj.counit.app N) =
      𝟙 B from adj.right_triangle_components N]
    rfl
  let P := (Scheme.Modules.pullback f).obj L
  let v := (coefficientMap f L B).app V s
  change frameCoefficientEquiv T P N (pulledFrame W L e f)
    ((Opens.map f.base).map (homOfLE h)).le
      ((twistMap P (adj.counit.app N)).app (f ⁻¹ᵁ V) v) = z
  exact (frame_map P (pulledFrame W L e f) ((Opens.map f.base).map (homOfLE h)).le
    (adj.counit.app N) v).trans ((congrArg ((adj.counit.app N).app (f ⁻¹ᵁ V))
      (frameCoefficient_originalMap W L B e f h s)).trans hh)

end Bivariate
end WP.NefFoundations
