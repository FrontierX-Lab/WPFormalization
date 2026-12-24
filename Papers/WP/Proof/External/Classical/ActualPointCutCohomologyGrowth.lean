import Papers.WP.Proof.External.Classical.ActualOneCurveCohomologyBounds
import Papers.WP.Proof.External.Classical.ActualOneCurveTwistsFromCartierSquares

/-! Growth of actual curve sections along repeated point cuts. -/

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

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {A B : X.Modules}

private def nativeCohomologyIso (q : X ⟶ Spec (CommRingCat.of K)) (e : A ≅ B) (i : ℕ) :
    actualNativeAffineModuleCohomology q A i ≃ₗ[K] actualNativeAffineModuleCohomology q B i := by
  let _ := structureHasExt X
  let f := (SheafOfModules.toSheaf X.ringCatSheaf).mapIso e
  refine { __ := nativeMap q e.hom i, invFun := nativeMap q e.inv i,
           left_inv := ?_, right_inv := ?_ }
  · intro x
    change Sheaf.H.map f.inv i (Sheaf.H.map f.hom i x) = x
    rw [← Sheaf.H.map_comp_apply, f.hom_inv_id, Sheaf.H.map_id_apply]
  · intro x
    change Sheaf.H.map f.hom i (Sheaf.H.map f.inv i x) = x
    rw [← Sheaf.H.map_comp_apply, f.inv_hom_id, Sheaf.H.map_id_apply]

theorem CurveFinite.transfer (h : CurveFinite q A) (e : A ≅ B) : CurveFinite q B := by
  let _ := h.fin₀
  let _ := h.fin₁
  exact ⟨Module.Finite.equiv (nativeCohomologyIso q e 0),
    Module.Finite.equiv (nativeCohomologyIso q e 1),
    (nativeCohomologyIso q e 2).toEquiv.subsingleton_congr.mp h.high⟩

/-- Given H² vanishing on the common support, a point restriction
propagates finiteness of cohomology to the next positive power. -/
theorem CurveFinite.pointStep {C : SurfacePointCut q} (h : CurveFinite q A)
    (s : RestrictionSequence A B (pointSheaf C))
    (hz : Subsingleton (actualNativeAffineModuleCohomology q B 2)) :
    CurveFinite q B := by
  obtain ⟨f, g, w, hs⟩ := s
  let S := ShortComplex.mk f g w
  let _ := h.fin₀
  let _ := h.fin₁
  let _ := C.functions_finite_rank.1
  let _ := Module.Finite.equiv (nativePointFunctions C).symm
  refine ⟨?_, Module.Finite.of_surjective _ (nativeMap_surjective q S hs 1
    (nativePointOne_zero C)), hz⟩
  have he : Function.Exact (nativeMap q f 0) (nativeMap q g 0).rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    exact (nativeMap_exact q S hs 0).linearMap_ker_eq
  apply Module.Finite.of_exact he
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Repeated point restrictions give matching linear bounds up to the
constant first cohomology at the origin. -/
theorem curve_sections_growth {C : SurfacePointCut q} (N : ℕ → X.Modules)
    (s : ∀ n, RestrictionSequence (N n) (N (n + 1)) (pointSheaf C))
    (h : ∀ n, CurveFinite q (N n)) (n : ℕ) :
    (h 0).terms.euler + (n : ℝ) * C.rank ≤
      Module.finrank K (actualNativeAffineModuleCohomology q (N n) 0) ∧
    (Module.finrank K (actualNativeAffineModuleCohomology q (N n) 0) : ℝ) ≤
      Module.finrank K (actualNativeAffineModuleCohomology q (N 0) 0) + (n : ℝ) * C.rank := by
  have he (m : ℕ) := (s m).point (h m) (h (m + 1))
  have hu : (h n).terms.euler = (h 0).terms.euler + (n : ℝ) * C.rank := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(he n).euler, ih, Nat.cast_succ]
      ring
  have hh : Module.finrank K (h n).terms.H₁ ≤ Module.finrank K (h 0).terms.H₁ := by
    clear hu
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (he n).first_bound.trans ih
  constructor
  · rw [← hu]
    exact sub_le_self _ (Nat.cast_nonneg _)
  · change (Module.finrank K (h n).terms.H₀ : ℝ) ≤
      Module.finrank K (h 0).terms.H₀ + (n : ℝ) * C.rank
    unfold CurveTerms.euler at hu
    linarith only [hu, (Nat.cast_le.mpr hh :
      (Module.finrank K (h n).terms.H₁ : ℝ) ≤ Module.finrank K (h 0).terms.H₁)]

end WP.NefFoundations.NativeCuts
