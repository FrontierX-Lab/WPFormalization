import Papers.WP.Proof.External.Classical.ActualHilbertMixedSlice

/-! Compute all three cycle degrees from the same finite window on W. -/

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

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {t : T ⟶ W} {R : Scheme.{0}} {n : ℕ}


theorem Window.point_degree [IsClosedImmersion t] [IsProper q]
    (h : Window q P L M (𝟙 W) n d) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    {a b : ℕ} {X : SurfacePointCut (t ≫ q)}
    (f : TwoLineFlag L M a b (X.i ≫ t)) (he : a + b = d) :
    (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) = diff (ranks q P L M n) a b := by
  let _ : IsFinite ((X.i ≫ t) ≫ q) := by rw [Category.assoc]; exact X.finite
  have hh := h.terminal hp hl hm f he
  rw [Category.assoc] at hh
  rw [X.degree_eq, Int.cast_natCast]
  exact hh

variable [IsProper q]

set_option maxHeartbeats 780000 in
-- The two terminal curve ideals determine three different pullback schemes.
theorem Window.scale (h : Window q P L M (𝟙 W) n d) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) {k : ℕ} (hk : 1 ≤ k) (hd : k < d)
    (cut : MixedCartierFlagSlice q L M (d - (k + 1)) (k - 1))
    {μ : ℕ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hc : ∀ i, i ≤ d → diff (ranks q P L M n) (d - i) i = r * μ i) :
    ScaledInterpolatingCartierSlice K μ k := by
  obtain ⟨T, t, X, Y, Z, flag, it, D, E, ι, κ, O, B, F, G, U, V, a, b,
    hO, hB, ho, hb, iu, iv, ca, cb, da, db, ⟨d₁⟩, ⟨d₂⟩, ⟨ea⟩, ⟨eb⟩, xx, xy, yy, test⟩ := cut
  let _ := flag.flag.isClosedImmersion
  have ea' := cartierEquations_of_framedIdeal a _ O hO ho
    (lineDualFrame _ O (actualFramedLinePower_overFrame D O F 1)) ea
  have eb' := cartierEquations_of_framedIdeal b _ B hB hb
    (lineDualFrame _ B (actualFramedLinePower_overFrame E B G 1)) eb
  have fa := TwoLineFlag.left t a flag ca ea' ⟨d₁ ≪≫ ea⟩
  have fb := TwoLineFlag.right t b flag cb eb' ⟨d₂ ≪≫ eb⟩
  refine ⟨T, t ≫ q, inferInstance, X, Y, Z, r, hr, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, he, hva, e⟩ := terminal_ideal d₁ xx
    have fx := TwoLineFlag.left (a ≫ t) v fa hv hva e
    rw [← Category.assoc, he, show d - (k + 1) + 1 + 1 = d - (k - 1) by omega] at fx
    exact (h.point_degree hp hl hm fx (by omega)).trans (hc _ (by omega))
  · obtain ⟨v, hv, he, hva, e⟩ := terminal_ideal d₂ xy
    have fy := TwoLineFlag.right (a ≫ t) v fa hv hva e
    rw [← Category.assoc, he, show d - (k + 1) + 1 = d - k by omega,
      show k - 1 + 1 = k by omega] at fy
    exact (h.point_degree hp hl hm fy (by omega)).trans (hc _ hd.le)
  · obtain ⟨v, hv, he, hvb, e⟩ := terminal_ideal d₂ yy
    have fz := TwoLineFlag.right (b ≫ t) v fb hv hvb e
    rw [← Category.assoc, he, show k - 1 + 1 = k by omega] at fz
    exact (h.point_degree hp hl hm fz (by omega)).trans (hc _ hd)
  · intro _
    exact ⟨it, D, E, ι, κ, O, B, F, G, U, V, a, b, hO, hB, ho, hb,
      iu, iv, ca, cb, da, db, ⟨ea⟩, ⟨eb⟩, xx, xy, yy, test⟩

end Bivariate
end WP.NefFoundations
