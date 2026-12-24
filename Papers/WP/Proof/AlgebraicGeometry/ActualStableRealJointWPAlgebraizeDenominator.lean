import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeZeros
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMaximal

/-! Removing all apparent poles on a smooth complex curve by continuity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

open Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation

variable {U : C.prestable.curve.Opens} (hU : IsAffineOpen U)
set_option quotPrecheck false
local notation "R" => Γ(C.prestable.curve,U)

theorem continuous_read (s : R) {x : Surface hr C} (hx : ⊤ ≤ x.point ⁻¹ᵁ U) :
    ContinuousAt (readSection s) x := by
  obtain ⟨D,hd⟩ := covered hr C x
  exact ((diskChart hr C D).symm.continuousAt_iff_continuousAt_comp_right hd).mpr
    (section_analytic s D hd hx).continuousAt

include hU in
theorem clear_denominator (a b : R) (hb : b ≠ 0) (φ : Surface hr C → ℂ)
    (hc : ∀ x, ⊤ ≤ x.point ⁻¹ᵁ U → ContinuousAt φ x)
    (he : ∀ x, ⊤ ≤ x.point ⁻¹ᵁ U → readSection a x = readSection b x * φ x) :
    ∃ s : R, ∀ x, ⊤ ≤ x.point ⁻¹ᵁ U → readSection s x = φ x := by
  have hxy : Nonempty U := by
    obtain ⟨x,hx⟩ := denominator_open b hb
    exact ⟨x,(X).basicOpen_le b hx⟩
  let _ := section_dedekind hU
  have hm (c d : R) (x : Surface hr C) (h : ⊤ ≤ x.point ⁻¹ᵁ U) :
      readSection (c * d) x = readSection c x * readSection d x := by
    simp only [readSection,dite_eq_left h,map_mul]
  have hd : b ∣ a := by
    by_contra h
    obtain ⟨m,_,f,hf,t,ht,hft⟩ := pole_witness hb h
    obtain ⟨x,hx,hw⟩ := realize_maximal hU hr m
    have hu := in_open.mp hx
    have hg : readSection f x = φ x * readSection t x := by
      refine cancel_continuous hU b hb (t := φ * readSection t) ?_
        (continuous_read f hu) ((hc x hu).mul (continuous_read t hu))
      intro y hy
      rw [← hm b f y hy,hft,hm a t y hy,he y hy,mul_assoc,Pi.mul_apply]
    rw [(hw t).mpr ht,mul_zero] at hg
    exact hf ((hw f).mp hg)
  obtain ⟨s,hs⟩ := hd
  refine ⟨s,fun x hx => cancel_continuous hU b hb ?_ (continuous_read s hx) (hc x hx)⟩
  intro y hy
  rw [← hm b s y hy,← hs,he y hy]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
