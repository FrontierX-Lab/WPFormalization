import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScalar

/-! Affine presentation of the actual canonical derivative on a neighbourhood of a disk centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting


namespace Patch

open Vertical Deligne.Adjunction Metric
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)

structure Presentation (r : C.prestable.curve) where
  R : Type
  [ring : CommRing R]
  m : aff R ⟶ (F D.i).chart.W
  b : aff R ⟶ k
  δ : Γ(aff R, ⊤)
  hm : m ≫ (F D.i).chart.span.right = b ≫ (P (F.onIndex D.i)).coordinates.point D.x
  [hV : IsOpenImmersion (pullback.lift m b hm)]
  y : k ⟶ aff R
  hy : y ≫ m = (F D.i).point (D.a 0)
  hb : y ≫ b = 𝟙 _
  hδ : letI := reduced_piece Q D.i
       ∀ w : Jet.D ⟶ aff R, w.appTop δ = 0 ↔
         critical (drop hr (Q.family D.i)) (w ≫ m ≫ (F D.i).chart.span.left)
  hscalar : ∀ z (a : k ⟶ aff R), z ∈ closedBall (0 : ℂ) D.disk.r →
    a ≫ m = (F D.i).point (D.a z) → a ≫ b = 𝟙 _ → complexPointEval a δ = D.scalar r z

attribute [instance] Presentation.ring Presentation.hV

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
