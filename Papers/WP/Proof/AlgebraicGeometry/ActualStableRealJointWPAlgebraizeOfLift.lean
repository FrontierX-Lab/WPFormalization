import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeGlue

/-! Reduce algebraization of maps entirely to lifting scalar holomorphic pullbacks. -/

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
variable {g n : ℕ}

theorem of_lift (hr : 2 < 2 * g + n)
    (hl : ∀ (Y Z : Physical.Object g n)
      [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
      (f : Surface hr Y → Surface hr Z), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f →
      (∀ z, {x | f x = z}.Finite) →
      ∀ (U : Y.prestable.curve.Opens) (V : Z.prestable.curve.Opens),
        IsAffineOpen U → IsAffineOpen V → (U : Set Y.prestable.curve).Nonempty →
        (∀ x : Surface hr Y, site x ∈ U → site (f x) ∈ V) →
        ∀ t : Γ(Z.prestable.curve,V), ∃ s : Γ(Y.prestable.curve,U),
          ∀ x : Surface hr Y, site x ∈ U → readSection s x = readSection t (f x)) :
    AlgebraicMaps hr := by
  intro Y Z _ _ f hf
  by_cases hn : ∃ z, ∀ x, f x = z
  · obtain ⟨z,hz⟩ := hn
    refine ⟨Y.prestable.projection ≫ z.point,?_,?_⟩
    · rw [Category.assoc,z.ground,Category.comp_id]
    intro x
    rw [← Category.assoc,x.ground,Category.id_comp,hz x]
  have h := fibres_finite hf hn
  choose U V hU hV hu hV' using matched_opens h
  have he (i : Y.prestable.curve) :
      ∃ a : (U i).toScheme ⟶ Z.prestable.curve, Represents f (U i).ι a :=
    affine_represents (hU i) (hV i) (hV' i)
      (hl Y Z f hf h (U i) (V i) (hU i) (hV i) ⟨i,hu i⟩ (hV' i))
  choose a ha using he
  exact glue_lifts U hu a ha

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
