import Papers.WP.Proof.External.NefIntersection
import Papers.WP.Proof.External.Classical.ActualMovingNefTeissierFromSections
import Papers.WP.Proof.External.Classical.ActualNefOnIntegralTwists

/-!
# The one-point nef interface from integral twists and sections

This adapter takes a fixed intersection realization. Geometric inputs are
required on its own divisor ring and for its own top integral.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.External

namespace WP.NefFoundations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- It suffices that each marked class has integral twists in S and that
moving representatives and regular point sections exist on S itself.
No moving data are needed for boundary classes or real rescalings. -/
theorem actualOnePointNefFromPointSections
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hne : (f ⁻¹' {genericPoint Y}).Nonempty)
    {P : PsiTheory} (I : IntersectionRealization.{0} P) (g : ℕ)
    {A : Type} [CommRing A] [Algebra ℝ A] (J : A →ₗ[ℝ] ℝ)
    (pull : (I.classes g 1).Carrier →ₐ[ℝ] A)
    (D : V →ₗ[ℝ] (I.classes g 1).Carrier) (S : Set V)
    (hψ : ∃ x H : V, D x = (I.classes g 1).psi 0 ∧
      ∀ m : ℕ, ((m : ℝ) + 1) • x + H ∈ S)
    (hκ : ∃ x H : V, D x = (I.classes g 1).kappa₁ ∧
      ∀ m : ℕ, ((m : ℝ) + 1) • x + H ∈ S)
    (hRep : MovingPowerRepresentatives f p (I.classes g 1) J pull D S)
    (cuts : ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℕ, 1 ≤ k → k < dimension g 1 →
      SurfaceCycleSectionCut K
        (fun j : ℕ => J (pull (D x) ^ (dimension g 1 - j) * pull (D y) ^ j)) k) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  obtain ⟨x, H, hx, hxH⟩ := hψ
  obtain ⟨y, L, hy, hyL⟩ := hκ
  refine ⟨⟨I, ⟨fun z => z ∈ D '' closure (positiveDivisorRays S), ?_⟩,
    ⟨x, mem_closure_rays_of_twists x H hxH, hx⟩,
    ⟨y, mem_closure_rays_of_twists y L hyL, hy⟩⟩⟩
  intro a b ha hb k hk hd
  refine mixedDegree_on_closed_rays D (I.classes g 1).integral S
    (dimension g 1) k hk hd ?_ ha hb
  intro u hu v hv
  exact actualMovingTeissierFromSections f p h hne g (I.classes g 1) J pull D S hRep cuts
    (D u) ⟨u, subset_closure hu, rfl⟩ (D v) ⟨v, subset_closure hv, rfl⟩ k hk hd

end WP.NefFoundations
