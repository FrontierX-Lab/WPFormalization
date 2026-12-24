import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainMatching

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable (hr : 2 < 2 * g + n) {C D : Physical.Object g n}
  [Smooth C.prestable.projection] [Smooth D.prestable.projection]

open Physical.Holonomy.Goldman.Periods.Filling

theorem unmarked_iso (e : punctured hr C ≃ₜ punctured hr D)
    (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : punctured hr C => (e x).val)) :
    ∃ u : C.prestable.curve ≅ D.prestable.curve,
      u.hom ≫ D.prestable.projection = C.prestable.projection ∧
      ∀ x : punctured hr C, x.val.point ≫ u.hom = (e x).val.point := by
  obtain ⟨E,hE⟩ := fill_plain hr e h
  obtain ⟨u,hu,hu'⟩ := Comparison.algebraic_maps hr C D E E.contMDiff
  obtain ⟨v,hv,hv'⟩ := Comparison.algebraic_maps hr D C E.symm E.symm.contMDiff
  exact ⟨⟨u,v,scheme_left hr hu hv hu' hv' E.symm_apply_apply,
    scheme_left hr hv hu hv' hu' E.apply_symm_apply⟩,hu,
    fun x => (hu' x.val).trans (congrArg Surface.point (hE x))⟩

theorem arbitrary_iso {g' n' : ℕ} (hr' : 2 < 2 * g' + n') {Z : Physical.Object g' n'}
    [Smooth Z.prestable.projection] (hg : g = g') (hn : n = n')
    (e : punctured hr C ≃ₜ punctured hr' Z)
    (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : punctured hr C => (e x).val)) :
    ∃ u : C.prestable.curve ≅ Z.prestable.curve,
      u.hom ≫ Z.prestable.projection = C.prestable.projection ∧
      ∀ x : punctured hr C, x.val.point ≫ u.hom = (e x).val.point := by
  subst g' n'
  exact unmarked_iso hr e h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
