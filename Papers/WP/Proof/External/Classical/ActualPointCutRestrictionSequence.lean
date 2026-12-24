import Papers.WP.Proof.External.Classical.ActualFiniteCutNativeSections
import Papers.WP.Proof.External.Classical.ActualIsolatedSupportNativeH1
import Papers.WP.Proof.External.Classical.ActualSurfaceNativeRestrictionTerms

/-!
# The curve restriction sequence with an actual point quotient

The finite scheme may be nonreduced and may have nonrational closed
points. Its ambient direct image has vanishing H¹ by isolated support,
without a separate quasi-coherence or comparison hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

private theorem pointTopology (C : SurfacePointCut q) : DiscreteTopology ↥C.terminal := by
  let : IsFinite (C.i ≫ q) := C.finite
  let : IsAffine C.terminal := isAffine_of_isAffineHom (C.i ≫ q)
  let R := Γ(C.terminal, ⊤)
  let : Algebra K R := (affineGroundConstantsTop (C.i ≫ q)).hom.toAlgebra
  let : Module.Finite K R := C.functions_finite_rank.1
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  let : DiscreteTopology (Spec R) := inferInstanceAs (DiscreteTopology (PrimeSpectrum R))
  exact C.terminal.isoSpec.hom.isOpenEmbedding.isEmbedding.discreteTopology

/-- For a finite point scheme the direct image H¹ vanishes on the
ambient scheme itself. -/
theorem nativePointOne_zero (C : SurfacePointCut q) :
    Subsingleton (actualNativeAffineModuleCohomology q (pointSheaf C) 1) := by
  let _ := structureHasExt X
  let _ := pointTopology C
  let : IsClosedImmersion C.i := C.closed
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj (pointSheaf C)
  let V (x : X) : X.Opens := ⟨(C.i '' {z | C.i z ≠ x})ᶜ,
    (C.i.isClosedMap _ (isClosed_discrete _)).isOpen_compl⟩
  have hv (x : X) : x ∈ V x := by
    rintro ⟨z, hz, he⟩
    exact hz he
  have he (x : X) (z : C.terminal) (hz : C.i z ∈ V x) : C.i z = x := by
    by_contra hn
    exact hz ⟨z, hn, rfl⟩
  apply isolated_nativeH1_zero F V hv
  intro x y hxy W hw
  have hz : C.i ⁻¹ᵁ W = ⊥ := by
    apply bot_unique
    intro z h
    have h' : C.i z ∈ V x ⊓ V y := hw h
    exact (hxy ((he x z h'.1).symm.trans (he y z h'.2))).elim
  change Subsingleton Γ(C.terminal, C.i ⁻¹ᵁ W)
  rw [hz]
  infer_instance

/-- A geometric point quotient supplies the exact cohomology sequence,
with no additional hypothesis about the point module. -/
theorem RestrictionSequence.point {A B : X.Modules} {C : SurfacePointCut q}
    (seq : RestrictionSequence A B (pointSheaf C)) (ha : CurveFinite q A)
    (hb : CurveFinite q B) : CurveCutExact ha.terms hb.terms C :=
  seq.curve ha hb C (nativePointFunctions C) (nativePointOne_zero C)

end WP.NefFoundations.NativeCuts
