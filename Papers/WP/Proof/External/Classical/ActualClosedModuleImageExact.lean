import Papers.WP.Proof.External.Classical.ActualFramedProjectionIso

/-! Image of a module short exact sequence along a closed immersion. -/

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

variable (f : T ⟶ W) [IsClosedImmersion f]

private theorem lift_open {x : T} (hx : f x ∈ U)
    (R : T.Opens) (hr : R ≤ f ⁻¹ᵁ U) (hx' : x ∈ R) :
    ∃ V : W.Opens, V ≤ U ∧ f x ∈ V ∧ f ⁻¹ᵁ V = R := by
  obtain ⟨B, hb, he⟩ := f.isClosedEmbedding.toIsEmbedding.toIsInducing.isOpen_iff.mp R.isOpen
  let D : W.Opens := ⟨B, hb⟩
  have h : f ⁻¹ᵁ D = R := SetLike.coe_injective he
  refine ⟨U ⊓ D, inf_le_left, ⟨hx, show x ∈ f ⁻¹ᵁ D by rw [h]; exact hx'⟩, ?_⟩
  change f ⁻¹ᵁ U ⊓ f ⁻¹ᵁ D = R
  rw [h, inf_eq_right.mpr hr]

set_option maxHeartbeats 1150000 in
-- The underlying additive sheaf detects epimorphisms by local lifts of sections.
theorem image_epi (S : ShortComplex T.Modules) (h : S.ShortExact) :
    Epi ((Scheme.Modules.pushforward f).map S.g) := by
  let D := schemeModuleUnderlyingAbComplex S
  let _ : Epi D.g := (shortExact_schemeModuleUnderlyingAb S h).epi_g
  let A := SheafOfModules.toSheaf W.ringCatSheaf
  apply Functor.epi_of_epi_map A
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (A.map _)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  by_cases hmem : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hmem
    obtain ⟨R, hr, hy, z, hz⟩ := local_lift_at D.g (f ⁻¹ᵁ U) s (x := y) hx
    obtain ⟨V, hv, hy', he⟩ := lift_open f hx R hr hy
    subst R
    exact ⟨V, hv, ⟨z, hz⟩, hy'⟩
  · let V : W.Opens := ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine ⟨U ⊓ V, inf_le_left, ⟨0, ?_⟩, ⟨hx, hmem⟩⟩
    apply TopCat.Presheaf.IsSheaf.section_ext D.X₃.property (U := op (f ⁻¹ᵁ (U ⊓ V)))
    intro y hy
    exact (hy.2 ⟨y, rfl⟩).elim

theorem image_shortExact (S : ShortComplex T.Modules) (h : S.ShortExact) :
    (S.map (Scheme.Modules.pushforward f)).ShortExact := by
  let _ := h.mono_f
  exact { exact := h.exact.map_of_mono_of_preservesKernel _ h.mono_f inferInstance
          mono_f := inferInstanceAs (Mono ((Scheme.Modules.pushforward f).map S.f))
          epi_g := image_epi f S h }

theorem image_sequence {A B C : T.Modules} (h : RestrictionSequence A B C) :
    RestrictionSequence ((Scheme.Modules.pushforward f).obj A)
      ((Scheme.Modules.pushforward f).obj B) ((Scheme.Modules.pushforward f).obj C) := by
  obtain ⟨a, b, w, hs⟩ := h
  let S := ShortComplex.mk a b w
  exact ⟨_, _, (S.map (Scheme.Modules.pushforward f)).zero, image_shortExact f S hs⟩

end Bivariate
end WP.NefFoundations
