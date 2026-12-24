import Papers.WP.Proof.AlgebraicGeometry.ActualValuedExceptionalFibre

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine


open Exceptional

variable {K : Type} [Field K] (σ : ℂ[X] →+* K) (hσ : σ X = 0)
local notation "o" => IsLocalRing.closedPoint K
local notation "F" => BaseChange.Fibre ℂ K σ
local notation "L" => RelativeP1.Line ℂ K σ
local notation "H" => RelativeP1.polynomialChart ℂ K σ
local notation "W₀" => BaseChange.polynomialChart ℂ K σ
local notation "m" => ConicContraction.morphism ℂ K σ false
local notation "J" => componentMorphism K

include hσ

set_option maxHeartbeats 1200000 in
-- Resolve the special fibre into the two actual projective components.
/-- Away from the centre the contraction is bijective. The exceptional
component meets the other component, and every affine tail point lies
on the exceptional component alone. -/
theorem special_conic :
    Function.Surjective (m) ∧
    (∀ x y, (m) x = (m) y → (m) x ≠ centre σ → x = y) ∧
    exceptional σ ∈ irreducibleComponents (F) ∧
    (∃ W ∈ irreducibleComponents (F), W ≠ exceptional σ ∧
      ∃ a, a ∈ W ∧ a ∈ exceptional σ) ∧
    tail σ 0 ≠ tail σ 1 ∧
    (∀ r : K, tail σ r ∈ exceptional σ ∧
      ∀ W ∈ irreducibleComponents (F), tail σ r ∈ W → W = exceptional σ) := by
  let e : (F) ≅ ProjectiveNode.conic K := GeneralFibreGlobal.zeroFibreIso ℂ K σ hσ
  have he : exceptional σ = e.hom ⁻¹' Set.range (J true) := exceptional_eq σ hσ
  have hc : exceptional σ ∈ irreducibleComponents (F) := by
    rw [he]
    exact component_preimage e (branch_is_component K true)
  have hw (z : Spec (CommRingCat.of (Polynomial K))) :
      (m) (W₀ false z) = H true z :=
    congrArg (fun f => f z) (show W₀ false ≫ m = H true from
      ConicContraction.polynomial_morphism ℂ K σ false false)
  refine ⟨?_,?_,hc,?_,?_,?_⟩
  · intro z
    by_cases hz : z = centre σ
    · obtain ⟨a,ha⟩ := hc.1.nonempty
      exact ⟨a,hz.symm ▸ ha⟩
    obtain ⟨y,hy⟩ := (away σ z).mp hz
    exact ⟨W₀ false y,(hw _).trans hy⟩
  · intro x y hxy hn
    obtain ⟨a,rfl⟩ := (Exceptional.preimage σ x).mp hn
    obtain ⟨b,rfl⟩ := (Exceptional.preimage σ y).mp (hxy ▸ hn)
    rw [hw,hw] at hxy
    exact congrArg (W₀ false) ((H true).isOpenEmbedding.injective hxy)
  · refine ⟨_,component_preimage e (branch_is_component K false),?_,?_⟩
    · intro h
      rw [he] at h
      apply branch_ranges_ne K true
      exact Set.preimage_injective.mpr (schemeIso_surjective e) h
    rw [he]
    obtain ⟨a,ha⟩ := schemeIso_surjective e (nodeSection K (o))
    refine ⟨a, ?_, ?_⟩ <;> rw [Set.mem_preimage, ha]
    · exact ⟨projectiveOrigin K (o),congrArg (fun f => f (o))
        (projectiveOrigin_to_node K false)⟩
    exact ⟨projectiveOrigin K (o),congrArg (fun f => f (o))
      (projectiveOrigin_to_node K true)⟩
  · intro h
    exact value_apart (0 : K) 1 (by simp) (o) (o) ((W₀ true).isOpenEmbedding.injective h)
  intro r
  have hn : tail σ r ∉ e.hom ⁻¹' Set.range (J false) := by
    have h : (Set.range (W₀ true))ᶜ = e.hom ⁻¹' Set.range (J false) := branch σ hσ true
    rw [← h]
    exact fun h' => h' ⟨value r (o),rfl⟩
  rw [he]
  constructor
  · have h : e.hom (tail σ r) ∈ Set.range (J false) ∪ Set.range (J true) := by
      rw [componentMorphism_cover]
      trivial
    exact h.resolve_left hn
  intro W hW ht
  rcases (conic_components K _).mp (component_image e hW) with h | h
  · exact (hn (show e.hom (tail σ r) ∈ Set.range (J false) from h ▸
      Set.mem_image_of_mem e.hom ht)).elim
  rw [← h, Set.preimage_image_eq _ e.hom.isOpenEmbedding.injective]

end WP.AlgebraicGeometry.MarkedCurves.SepTree
