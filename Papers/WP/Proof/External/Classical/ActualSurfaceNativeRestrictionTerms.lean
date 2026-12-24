import Papers.WP.Proof.External.Classical.ActualNativeModuleCutCohomology

/-!
# Restriction terms from short exact sequences of scheme modules

Cohomology is taken on the single ambient scheme. Thus modules supported
on a curve are viewed by their direct image, without identifying classes
in the intersection ring with numerical degrees.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

/-- The displayed surface cohomology groups are finite. -/
structure SurfaceFinite (q : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules) : Prop where
  fin₀ : Module.Finite K (actualNativeAffineModuleCohomology q M 0)
  fin₁ : Module.Finite K (actualNativeAffineModuleCohomology q M 1)
  fin₂ : Module.Finite K (actualNativeAffineModuleCohomology q M 2)

/-- Finiteness in degrees zero and one, with vanishing in degree two. -/
structure CurveFinite (q : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules) : Prop where
  fin₀ : Module.Finite K (actualNativeAffineModuleCohomology q M 0)
  fin₁ : Module.Finite K (actualNativeAffineModuleCohomology q M 1)
  high : Subsingleton (actualNativeAffineModuleCohomology q M 2)

def SurfaceFinite.terms {M : X.Modules} (h : SurfaceFinite q M) : SurfaceTerms K :=
  ⟨_, _, _, h.fin₀, h.fin₁, h.fin₂⟩

def CurveFinite.terms {M : X.Modules} (h : CurveFinite q M) : CurveTerms K :=
  ⟨_, _, h.fin₀, h.fin₁⟩

/-- Literal short exact sequence of the three original module sheaves. -/
def RestrictionSequence (A B C : X.Modules) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

/-- The seven maps and all six interior exactness conditions are automatic
from a short exact sequence of the three sheaves. -/
theorem RestrictionSequence.surface {A B C : X.Modules} (seq : RestrictionSequence A B C)
    (ha : SurfaceFinite q A) (hb : SurfaceFinite q B) (hc : CurveFinite q C) :
    SurfaceCutExact ha.terms hb.terms hc.terms := by
  obtain ⟨f, g, w, h⟩ := seq
  let S := ShortComplex.mk f g w
  exact ⟨nativeMap q f 0, nativeMap q g 0, nativeBoundary q S h 0,
    nativeMap q f 1, nativeMap q g 1, nativeBoundary q S h 1, nativeMap q f 2,
    nativeMap_injective q S h, nativeMap_exact q S h 0, nativeMap_boundary_exact q S h 0,
    nativeBoundary_map_exact q S h 0, nativeMap_exact q S h 1,
    nativeMap_boundary_exact q S h 1, nativeBoundary_map_exact q S h 1,
    nativeMap_surjective q S h 2 hc.high⟩

/-- The curve-to-point sequence with an explicitly identified H⁰ of the
quotient. Its value space is the algebra of the terminal point scheme. -/
theorem RestrictionSequence.curve {A B C : X.Modules} (seq : RestrictionSequence A B C)
    (ha : CurveFinite q A) (hb : CurveFinite q B) (P : SurfacePointCut q)
    (e : actualNativeAffineModuleCohomology q C 0 ≃ₗ[K] P.functions)
    (hz : Subsingleton (actualNativeAffineModuleCohomology q C 1)) :
    CurveCutExact ha.terms hb.terms P := by
  obtain ⟨f, g, w, h⟩ := seq
  let S := ShortComplex.mk f g w
  let r := nativeMap q g 0
  let δ := nativeBoundary q S h 0
  refine ⟨nativeMap q f 0, e.toLinearMap.comp r, δ.comp e.symm.toLinearMap,
    nativeMap q f 1, nativeMap_injective q S h, ?_, ?_, ?_, nativeMap_surjective q S h 1 hz⟩
  · intro y
    exact (e.map_eq_zero_iff).trans (nativeMap_exact q S h 0 y)
  · intro y
    change δ (e.symm y) = 0 ↔ ∃ x, e (r x) = y
    exact (nativeMap_boundary_exact q S h 0 (e.symm y)).trans
      (exists_congr fun _ => e.eq_symm_apply)
  · intro y
    refine (nativeBoundary_map_exact q S h 0 y).trans ?_
    change (∃ x, δ x = y) ↔ ∃ x, δ (e.symm x) = y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, congrArg δ (e.symm_apply_apply x)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, rfl⟩

end WP.NefFoundations.NativeCuts
