import Papers.WP.Proof.External.Classical.ActualOnePointNefOfIntegralCartierSlices

/-! Upper and lower bounds using only the first two cohomology groups. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    {A B C : T.Modules}

local notation "H" => actualNativeAffineModuleCohomology q

/-- The two terms needed in the lower bound, with no hypothesis in degree two. -/
structure LowFinite (q : T ⟶ Spec (CommRingCat.of K)) (M : T.Modules) : Prop where
  fin₀ : Module.Finite K (actualNativeAffineModuleCohomology q M 0)
  fin₁ : Module.Finite K (actualNativeAffineModuleCohomology q M 1)

def lowEuler (q : T ⟶ Spec (CommRingCat.of K)) (M : T.Modules) : ℝ :=
  (Module.finrank K (actualNativeAffineModuleCohomology q M 0) : ℝ) -
    Module.finrank K (actualNativeAffineModuleCohomology q M 1)

private theorem bounded_middle {U V W : ModuleCat.{0} K}
    {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : Function.Exact f g)
    (hu : Module.Finite K U) (hw : Module.Finite K W) : Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, h.linearMap_ker_eq]
  apply Module.Finite.of_exact he
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

private theorem exact_rank {U V W : ModuleCat.{0} K} (hv : Module.Finite K V)
    {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : Function.Exact f g) :
    (Module.finrank K g.range : ℝ) + Module.finrank K f.range = Module.finrank K V := by
  have e := g.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq] at e
  exact_mod_cast e

theorem RestrictionSequence.low_forward (s : RestrictionSequence A B C)
    (ha : LowFinite q A) (hc : CurveFinite q C) : LowFinite q B := by
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  exact ⟨bounded_middle (nativeMap_exact q S h 0) ha.fin₀ hc.fin₀,
    bounded_middle (nativeMap_exact q S h 1) ha.fin₁ hc.fin₁⟩

/-- Truncating after first cohomology gives an inequality in the direction
required for a lower bound on the number of sections. -/
theorem RestrictionSequence.low_euler_le (s : RestrictionSequence A B C)
    (ha : LowFinite q A) (hc : CurveFinite q C) :
    lowEuler q A + lowEuler q C ≤ lowEuler q B := by
  have hb := s.low_forward ha hc
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  have h₀ := exact_rank hb.fin₀ (nativeMap_exact q S h 0)
  have h₁ := exact_rank hc.fin₀ (nativeMap_boundary_exact q S h 0)
  have h₂ := exact_rank ha.fin₁ (nativeBoundary_map_exact q S h 0)
  have h₃ := exact_rank hb.fin₁ (nativeMap_exact q S h 1)
  rw [LinearMap.finrank_range_of_inj (nativeMap_injective q S h)] at h₀
  let _ := hc.fin₁
  have h₄ : (Module.finrank K (nativeMap q S.g 1).range : ℝ) ≤
      Module.finrank K (H C 1) :=
    Nat.cast_le.mpr (Submodule.finrank_le _)
  unfold lowEuler
  linarith only [h₀, h₁, h₂, h₃, h₄]

/-- Left exactness suffices for the upper bound. -/
theorem RestrictionSequence.sections_le (s : RestrictionSequence A B C)
    (ha : Module.Finite K (H A 0)) (hc : Module.Finite K (H C 0)) :
    Module.Finite K (H B 0) ∧
    (Module.finrank K (H B 0) : ℝ) ≤ (Module.finrank K (H A 0) : ℝ) +
      Module.finrank K (H C 0) := by
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  have hb := bounded_middle (nativeMap_exact q S h 0) ha hc
  have h₀ := exact_rank hb (nativeMap_exact q S h 0)
  rw [LinearMap.finrank_range_of_inj (nativeMap_injective q S h)] at h₀
  have h₁ : (Module.finrank K (nativeMap q S.g 0).range : ℝ) ≤
      Module.finrank K (H C 0) := Nat.cast_le.mpr (Submodule.finrank_le _)
  exact ⟨hb, by linarith only [h₀, h₁]⟩

end WP.NefFoundations.NativeCuts
