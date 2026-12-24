import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeFraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeConstant

/-! Pullback of a regular section on any nonempty open is meromorphic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation

theorem mer_pull {D : StableMarkedCurveFamily k₀ g n} [Smooth D.prestable.projection]
    (f : Surface hr C → Surface hr D) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f)
    (hfin : ∀ y, {x | f x = y}.Finite) {V : D.prestable.curve.Opens}
    (hv : (V : Set D.prestable.curve).Nonempty) (s : Γ(D.prestable.curve,V))
    (x : Surface hr C) : Mer (readSection s ∘ f) x := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (x := site (f x)) (U := ⊤) trivial
  obtain ⟨a,b,W,hW,he⟩ := read_fraction hU hr ⟨_,hx⟩ hv s
  have ha : Hol (readSection a ∘ f) x :=
    (hol_section a hx).comp x ((hf x).of_le (by simp))
  have hb : Hol (readSection b ∘ f) x :=
    (hol_section b hx).comp x ((hf x).of_le (by simp))
  have ht := (exceptional hr hW).biUnion (fun z _ => hfin z)
  apply Mer.of_quotient _ _ ha hb
  filter_upwards [off_finite ht x] with y hy
  apply he
  by_contra hn
  exact hy (Set.mem_iUnion₂.mpr ⟨f y,hn,rfl⟩)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
