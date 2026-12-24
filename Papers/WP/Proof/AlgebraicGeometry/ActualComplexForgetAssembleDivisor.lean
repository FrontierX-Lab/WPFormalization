import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneOrderSum

/-! An actual plane divisor assembled from signed expressions on the marked disks. -/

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


namespace Orders

open SignedDegree Deligne.Adjunction

attribute [local instance] separated

local notation "X" => C.prestable.curve

variable {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)



open Pieces.Moving.Radial
variable [Smooth C.prestable.projection] (D : Patch F C)

local notation "Ω" => Deligne.Adjunction.atlas C
local notation "m" => System.mass (C := C) (location B) (amount B) (D.disk.point 0)

open Collision (markedLine)
variable (S : System F C) (R : Q.Pairs) (G : ∀ a, Display B (S.patch a))
local notation "L" => markedLine R 0
local notation "P₀" => S.charts R
variable [∀ i, LocallyOfFiniteType (Z i).ground]

def compatible : Prop :=
  ∀ a b z, a ≠ b → z ∈ (S.cover.change a b).source →
    ∃ u : Arrow R, u.i = (S.patch a).i ∧ u.j = (S.patch b).i ∧
      (P₀).param a z ∈ (realDiagram R).overlap u ∧
      (realDiagram R).arrow u ∘ (P₀).param a =ᶠ[𝓝 z]
        (P₀).param b ∘ S.cover.change a b ∧
      ∀ᶠ y in 𝓝 z, (L).changeFrame u ((P₀).param a y) * (S.patch a).scalar (G a).index y *
        (S.disk a).ratio Ω (G a).index (G b).index y =
        (S.patch b).scalar (G b).index (S.cover.change a b y)

theorem assemble (hs : ∀ i, (S.patch i).protects (location B))
    (ht : compatible B S R G) :
    ∃ T : (P₀).Divisor L, (∑ a, (T.order a : ℝ)) = 2 * (g : ℝ) - 2 + n := by
  obtain ⟨r,hr,hp,ha⟩ := S.radii (location B) (amount B) hs
  refine ⟨⟨fun a => System.mass (C := C) (location B) (amount B) ((S.disk a).point 0),
    r,hr,fun i => (G i).u,fun i => (G i).smooth,fun i => (G i).live,
    hp,?_,ha,?_⟩,total_orders B S hs⟩
  · intro i z hz
    filter_upwards [(S.cover.change i i).open_source.eventually_mem hz] with y hy
    obtain ⟨h₁,h₂,h₃⟩ := S.changes i i hy
    exact (S.disk i).inj (ball_subset_closedBall h₂) (ball_subset_closedBall h₁) h₃.symm
  intro i l z hn hz
  obtain ⟨u,hi,hl,hu,he,h⟩ := ht i l z hn hz
  refine ⟨u,hi,hl,hu,he,?_⟩
  filter_upwards [h,(S.cover.change i l).open_source.eventually_mem hz] with y hy hy'
  obtain ⟨h₁,h₂,h₃⟩ := S.changes i l hy'
  exact (G i).rewrite_at (G l) h₁ h₂ h₃ (overlap_avoids S i l hs hn hy') _ hy

theorem degree (hs : ∀ i, (S.patch i).protects (location B))
    (ht : compatible B S R G) (c : OpenComplexLineConnection (realDiagram R) L) :
    (P₀).integral c.curvature = 2 * (g : ℝ) - 2 + n := by
  obtain ⟨T,hT⟩ := assemble B S R G hs ht
  exact (T.degree_eq_sum c).trans hT

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
