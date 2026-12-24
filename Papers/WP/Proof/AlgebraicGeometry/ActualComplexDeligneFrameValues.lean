import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameDisk

/-! Simultaneous comparison with the four disk equations by one analytic unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
open Deligne.Coefficients

local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G

variable {H : StableMarkedCurveFamily (pt ℂ) g n}
    (f : H.prestable.curve ⟶ G.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (actualStableCanonicalLogarithmicLine_arbitraryBase G) ≅
      actualStableCanonicalLogarithmicLine_arbitraryBase H)
    (D : Forget.Fibre.Disk H.prestable.projection)
    {i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size}
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase H).size}
local notation "B" => actualStableLogarithmicFiniteFrames_arbitraryBase H
open Metric Pieces.Moving


variable {x : ℂ} {t : ℂ → Point G.prestable.curve}
    {ρ : ringOf G →+* ringOf H}

def Compares (G : StableMarkedCurveFamily (pt R) g n)
    {H : StableMarkedCurveFamily (pt ℂ) g n}
    (D : Forget.Fibre.Disk H.prestable.projection)
    (ρ : ringOf G →+* ringOf H) (x : ℂ) (t : ℂ → Point G.prestable.curve)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size)
    (j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase H).size) : Prop :=
  ∃ c : ℂ → ℂ, AnalyticAt ℂ c x ∧ c x ≠ 0 ∧
    ∀ {d u : ℕ} (v : actualStablePowerPiece G d) (C : Symbol.Cut H d u),
      ρ v.val = C.eqn → ∀ᶠ z in 𝓝 x,
        reading G v i (t z) = c z ^ d * Evaluation.coeff D j C z

theorem compares_of_pullback
    (hρ : ρ = actualRankOneSectionRing_pullbackToFrames (charts G) (A).frame f b
      (A).covers (charts H) (B).frame (B).covers)
    (hx : x ∈ closedBall (0 : ℂ) D.r) (ht : ∀ᶠ z in 𝓝 x, D.point z ≫ f = t z)
    (hi : inFrame G (t x) i) (hj : inFrame H (D.point x) j) :
    Compares G D ρ x t i j := by
  rw [← ht.self_of_nhds] at hi
  obtain ⟨ha,hb⟩ := diskUnit_regular f b D hx hi hj
  refine ⟨fun z => (diskUnit f b D i j z)⁻¹,ha.inv hb,inv_ne_zero hb,?_⟩
  intro d u v C h
  have hi' : ⊤ ≤ D.point x ⁻¹ᵁ (f ⁻¹ᵁ charts G i) := hi
  filter_upwards [ht,D.on_open hx hi',D.on_open hx hj,ha.continuousAt.eventually_ne hb]
    with z hz h₁ h₂ h₃
  rw [← hz,disk_coeff_along f b D h₁ h₂ v C (hρ ▸ h), inv_pow, inv_mul_cancel_left₀
    (pow_ne_zero _ h₃)]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
