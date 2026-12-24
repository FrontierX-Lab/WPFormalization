import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskEmbeddedDerivative

/-! The vertical direction remains nonzero in total-space coordinates. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Patch

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable {U : Scheme.{0}} [IsAffine U] (u : U ⟶ (P.family j).family.prestable.curve)
  [IsOpenImmersion u]
  (A : LocalChart (u ≫ (P.family j).family.prestable.projection ≫ (P.family j).ground) (d + 1))
  {w : Model (d + 1)} {z : ℂ}


variable {f : Model d × ℂ → Model (d + 1)} (hf : AnalyticAt ℂ f (x, z))
    (hg : ∀ᶠ p in 𝓝 (x, z), f p ∈ A.domain ∧ A.point (f p) ≫ u = D.familyPoint R hx he hY hZ p)

include hf hg

theorem nonzero_axis (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    fderiv ℂ f (x, z) (0,1) ≠ 0 := by
  let m := (P.family j).family.prestable.projection
  let b := (P j).coordinates.point x
  let i := pullback.fst m b
  let q := m ≫ (P.family j).ground
  let _ : IsClosedImmersion b :=
    isClosedImmersion_of_comp_eq_id (P.family j).ground b ((P j).coordinates.ground_eq hx)
  let _ : IsClosedImmersion i := by unfold i; infer_instance
  have h : i ≫ q = (P.curve j x).prestable.projection := by
    rw [show q = m ≫ _ from rfl,← Category.assoc,show i ≫ m = _ from pullback.condition,
      Category.assoc,show b ≫ (P.family j).ground = 𝟙 _ from (P j).coordinates.ground_eq hx,
      Category.comp_id]
    rfl
  let a := fun t : ℂ => (x,t)
  have ha : HasDerivAt a (0,1) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id' z)
  have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt z ha
  have hi : deriv (f ∘ a) z ≠ 0 := by
    have hg₀ := hg.self_of_nhds
    refine D.disk.embedded_derivative (w := f (x,z)) (g := f ∘ a) i h u A hz hg₀.1
      ((D.family_at R hx he hY hZ hz).symm.trans hg₀.2.symm) hd.differentiableAt ?_
    filter_upwards [ha.continuousAt.eventually hg] with y hy hy'
    exact ⟨hy.1,hy.2.trans (D.family_at R hx he hY hZ hy')⟩
  exact hd.deriv ▸ hi
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
