import Papers.WP.Proof.External.Classical.ActualPointCutCohomologyGrowth

/-! Cohomology finiteness in both directions of the actual restriction grid. -/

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

private theorem bounded_middle {U V W : ModuleCat.{0} K}
    {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : Function.Exact f g)
    (hu : Module.Finite K U) (hw : Module.Finite K W) : Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, h.linearMap_ker_eq]
  apply Module.Finite.of_exact he
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Moving forward in the positive direction uses the original surface
and the restricted curve, with no finiteness assumption on the next twist. -/
theorem RestrictionSequence.surface_forward (s : RestrictionSequence A B C)
    (ha : SurfaceFinite q A) (hc : CurveFinite q C) : SurfaceFinite q B := by
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  let _ := ha.fin₂
  exact ⟨bounded_middle (nativeMap_exact q S h 0) ha.fin₀ hc.fin₀,
    bounded_middle (nativeMap_exact q S h 1) ha.fin₁ hc.fin₁,
    Module.Finite.of_surjective _ (nativeMap_surjective q S h 2 hc.high)⟩

/-- Moving to the kernel instead controls H¹ and H² by the preceding
connecting arrows. -/
theorem RestrictionSequence.surface_backward (s : RestrictionSequence A B C)
    (hb : SurfaceFinite q B) (hc : CurveFinite q C) : SurfaceFinite q A := by
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  let _ := hb.fin₀
  exact ⟨Module.Finite.of_injective _ (nativeMap_injective q S h),
    bounded_middle (nativeBoundary_map_exact q S h 0) hc.fin₀ hb.fin₁,
    bounded_middle (nativeBoundary_map_exact q S h 1) hc.fin₁ hb.fin₂⟩

/-- The inverse step for a point quotient requires H² vanishing only on
its curve support, not any additional numerical input. -/
theorem CurveFinite.pointBack {X : SurfacePointCut q} (hb : CurveFinite q B)
    (s : RestrictionSequence A B (pointSheaf X))
    (hz : Subsingleton (actualNativeAffineModuleCohomology q A 2)) : CurveFinite q A := by
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  let _ := hb.fin₀
  let _ := X.functions_finite_rank.1
  exact ⟨Module.Finite.of_injective _ (nativeMap_injective q S h),
    bounded_middle (nativeBoundary_map_exact q S h 0)
      (Module.Finite.equiv (nativePointFunctions X).symm) hb.fin₁, hz⟩

/-- Propagate the three initial surface witnesses along the first row
and then down every column of the negative-positive grid. -/
theorem surface_grid_finite (S A : ℕ → ℕ → T.Modules) (B : ℕ → T.Modules)
    {X Y Z : SurfacePointCut q}
    (row : ∀ i j, RestrictionSequence (S (i + 1) j) (S i j) (A i j))
    (col : ∀ j, RestrictionSequence (S 0 j) (S 0 (j + 1)) (B j))
    (xx : ∀ i j, RestrictionSequence (A (i + 1) j) (A i j) (pointSheaf X))
    (xy : ∀ i j, RestrictionSequence (A i j) (A i (j + 1)) (pointSheaf Y))
    (yy : ∀ j, RestrictionSequence (B j) (B (j + 1)) (pointSheaf Z))
    (az : ∀ i j, Subsingleton (actualNativeAffineModuleCohomology q (A i j) 2))
    (bz : ∀ j, Subsingleton (actualNativeAffineModuleCohomology q (B j) 2))
    (s₀ : SurfaceFinite q (S 0 0)) (s₁ : SurfaceFinite q (S 1 0))
    (s₂ : SurfaceFinite q (S 0 1)) (i j : ℕ) : SurfaceFinite q (S i j) := by
  have a₀ (k : ℕ) : CurveFinite q (A 0 k) := by
    induction k with
    | zero => exact (row 0 0).curveFinite s₁ s₀ (az 0 0)
    | succ k ih => exact ih.pointStep (xy 0 k) (az _ _)
  have a (r k : ℕ) : CurveFinite q (A r k) := by
    induction r with
    | zero => exact a₀ _
    | succ r ih => exact ih.pointBack (xx r k) (az _ _)
  have b (k : ℕ) : CurveFinite q (B k) := by
    induction k with
    | zero => exact (col 0).curveFinite s₀ s₂ (bz 0)
    | succ k ih => exact ih.pointStep (yy k) (bz _)
  have z (k : ℕ) : SurfaceFinite q (S 0 k) := by
    induction k with
    | zero => exact s₀
    | succ k ih => exact (col k).surface_forward ih (b k)
  induction i with
  | zero => exact z _
  | succ i ih => exact (row i j).surface_backward ih (a i j)

end WP.NefFoundations.NativeCuts
