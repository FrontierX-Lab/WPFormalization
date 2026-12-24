import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkBase

/-! Simultaneous construction for the whole fibre and any additional finite divisor supports. -/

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


namespace System

open SmoothingDensity
local notation:max "pt " B:max => Spec (CommRingCat.of B)

variable {j : Index Y} {x : Model d}

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "C₀" => Pieces.curve P j x

theorem marked_cover (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    [Smooth (P.curve j x).prestable.projection]
    {M : Set (Point (P.curve j x).prestable.curve)} (hM : M.Finite) :
    ∃ (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base)
      (_ : IsOpenImmersion p) (s : Model d → Point (pt B))
      (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
      (_ : Smooth (cartesianStableFamily base p).prestable.projection)
      (S : System F (P.curve j x)),
      let G := cartesianStableFamily base p
      AnalyticPoints s x ∧ S.Isolates (M ∪ Set.range (C₀).prestable.marks) ∧
      ∀ r z, z ∈ closedBall (0 : ℂ) (S.disk r).r →
        let D := S.patch r
        ∀ i, inFrame G (D.lifted R hx p s hs (D.a z)) i →
          ∃ u, AnalyticAt ℂ u (D.a z) ∧ u (D.a z) ≠ 0 ∧
            D.quotientAt R hx p s hs i z u := by
  obtain ⟨B,hB,p,hp,s,hg,ha,hs⟩ := smooth_affine_base hx
  obtain ⟨S,hS⟩ := exists_isolating hr F (P.curve j x) he hY hZ
    (hM.union (Set.finite_range (C₀).prestable.marks))
  refine ⟨B,hB,p,hp,s,hs,hg,S,ha,hS,?_⟩
  intro r z hz D i hi
  exact D.quotient_exists R hx p s hs he hY hZ hz
    (fun l hl => hS r z hz (Or.inr ⟨l,hl.symm⟩)) i hi

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
