import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeUniformizer

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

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


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

def away (x : M) : C.prestable.curve.Opens := ⟨{site x}ᶜ,(site_closed x).isOpen_compl⟩

omit [Smooth C.prestable.projection] in
theorem away_iff {y : M} : site y ∈ away x ↔ y ≠ x := site_injective.ne_iff

theorem extend_puncture (x : M) (hU : (U : Set (X)).Nonempty) :
    ∃ W : C.prestable.curve.Opens, site x ∈ W ∧ W ⊔ away x = ⊤ ∧
      W ⊓ away x ≤ U ∧ U ≤ W := by
  have hc : IsClosed ((U : Set (X)) ∪ {site x})ᶜ := by
    let S := ((U : Set (X)) ∪ {site x})ᶜ
    have hf : S.Finite := (complement hU).1.subset fun _ hy ha => hy (Or.inl ha)
    have he : S = ⋃ y ∈ S, ({y} : Set (X)) := by simp
    change IsClosed S
    rw [he]
    exact hf.isClosed_biUnion fun y hy => (complement hU).2 y fun h => hy (Or.inl h)
  refine ⟨⟨_,isClosed_compl_iff.mp hc⟩,Or.inr rfl,?_,?_,fun _ hy => Or.inl hy⟩
  · apply top_unique
    intro y _
    by_cases hy : y = site x
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
  · exact fun y hy => hy.1.resolve_right hy.2

omit [Smooth C.prestable.projection] in
theorem reciprocal {W : C.prestable.curve.Opens} (t : Γ(X,U))
    (h : W ≤ (X).basicOpen t) :
    ∃ r : Γ(X,W), ∀ y : M, site y ∈ W → readSection r y = (readSection t y)⁻¹ := by
  have hu := h.trans ((X).basicOpen_le t)
  have hh : IsUnit (actualPoleRestrict hu t) := by
    rw [← actualPoleRestrict_comp h ((X).basicOpen_le t)]
    exact ((X).toRingedSpace.isUnit_res_basicOpen t).map (actualPoleRestrict h).hom
  obtain ⟨r,he⟩ := isUnit_iff_exists_inv.mp hh
  refine ⟨r,fun y hy => ?_⟩
  rw [← read_restrict hu t hy,readSection,readSection,dite_eq_left (in_open.mp hy),
    dite_eq_left (in_open.mp hy)]
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul,he,map_one])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
