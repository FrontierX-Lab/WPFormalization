import Papers.WP.Proof.External.Classical.ActualClosedCutIdealEuler

/-!
# Finiteness of restricted cohomology from ambient terms

The first two groups of the quotient sit between finite-dimensional
surface cohomology groups in the actual long exact sequence. Their
finiteness is therefore independent of any curve properness theorem.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

private theorem finite_middle {V W Z : ModuleCat.{0} K}
    {f : V →ₗ[K] W} {g : W →ₗ[K] Z} (h : Function.Exact f g)
    (hf : Module.Finite K V) (hg : Module.Finite K Z) : Module.Finite K W := by
  have he : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, h.linearMap_ker_eq]
  apply Module.Finite.of_exact he
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- The quotient in the restriction sequence inherits finiteness in
degrees zero and one. Only the upper-dimensional vanishing is separate. -/
theorem RestrictionSequence.curveFinite {A B C : X.Modules}
    (seq : RestrictionSequence A B C) (ha : SurfaceFinite q A) (hb : SurfaceFinite q B)
    (hz : Subsingleton (actualNativeAffineModuleCohomology q C 2)) : CurveFinite q C := by
  obtain ⟨f, g, w, h⟩ := seq
  let S := ShortComplex.mk f g w
  exact ⟨finite_middle (nativeMap_boundary_exact q S h 0) hb.fin₀ ha.fin₁,
    finite_middle (nativeMap_boundary_exact q S h 1) hb.fin₁ ha.fin₂, hz⟩

/-- An injective sheaf map supplies the sequence with its actual cokernel. -/
theorem restriction_of_mono {A B : X.Modules} (f : A ⟶ B) [Mono f] :
    RestrictionSequence A B (cokernel f) :=
  ⟨f, cokernel.π f, cokernel.condition f, { exact := ShortComplex.exact_cokernel f }⟩

/-- An identification of the quotient with a geometric point module
turns a monomorphism into the actual restriction sequence for that cut. -/
theorem restriction_of_mono_iso {A B C : X.Modules} (f : A ⟶ B) [Mono f]
    (e : cokernel f ≅ C) : RestrictionSequence A B C := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  let T := ShortComplex.mk f (cokernel.π f ≫ e.hom) (by rw [cokernel.condition_assoc, zero_comp])
  let E : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    (by simp [S, T]) (by simp [S, T])
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  exact ⟨T.f, T.g, T.zero, ShortComplex.shortExact_of_iso E hs⟩

end WP.NefFoundations.NativeCuts
