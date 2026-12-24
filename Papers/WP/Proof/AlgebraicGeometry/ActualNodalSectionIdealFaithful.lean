import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealAnnihilator
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCoefficientCokernel

/-! The coefficient in the section-ideal dual really is a copy of the
structure sheaf on the original base, including its nilpotents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {Y S : Scheme.{0}} [IsLocallyNoetherian S]
    (q : Y ⟶ S) [GeometricallyConnected q] [GeometricallyReduced q] [Flat q]
    (σ : S ⟶ Y) [IsClosedImmersion σ] (hσ : σ ≫ q = 𝟙 _)

include hσ

set_option maxHeartbeats 2300000 in
-- Realize the affine point on the same geometric fibre and compare the original marking ideals.
/-- Multiplication on the retained ideal is faithful on each affine chart
over an affine open of the base, before any reduction. -/
theorem actualSectionIdeal_coefficient_injective_over_affine
    (hdim : ∀ y, topologicalKrullDim ↥(q.fiber y) = 1)
    (U : S.affineOpens) (V : Y.affineOpens) (hV : V.val ≤ q ⁻¹ᵁ U.val) :
    Function.Injective (idealDualCoefficientInclusion (σ.ker.ideal V)) := by
  let R := Γ(S,U.val)
  let A := Γ(Y,V.val)
  let f := q.appLE _ _ hV
  let _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra R A := f.hom.toAlgebra
  let _ : Module.Flat R A := q.flat_appLE U.property V.property hV
  have he : Spec.map f ≫ U.property.fromSpec = V.property.fromSpec ≫ q :=
    IsAffineOpen.SpecMap_appLE_fromSpec q U.property V.property hV
  have red (p : PrimeSpectrum R) : _root_.IsReduced (A ⧸ p.asIdeal.map (algebraMap R A)) :=
    actualAffinePrimeSpecialization_reduced q U.property.fromSpec V.property.fromSpec he p
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine actualAffineIdeal_noAnnihilator (σ.ker.ideal V) red ?_ x ?_
  · intro b P hb
    have hP : V.property.fromSpec P ∈ Y.basicOpen b := by
      change P ∈ V.property.fromSpec ⁻¹ᵁ Y.basicOpen b
      rw [V.property.fromSpec_preimage_basicOpen]
      exact hb
    obtain ⟨z,hz,heq,hz'⟩ := actualCurveSection_fibre_off q σ hσ hdim (Y.basicOpen b) hP
    have hzV : z ∈ V.val := Y.basicOpen_le b hz
    have hR : z ∈ Set.range V.property.fromSpec := V.property.range_fromSpec.symm ▸ hzV
    obtain ⟨Q,rfl⟩ := hR
    refine ⟨Q,?_,?_,?_⟩
    · change Q ∈ PrimeSpectrum.basicOpen b
      rw [← V.property.fromSpec_preimage_basicOpen]
      exact hz
    · suffices h : Spec.map f Q = Spec.map f P from congrArg PrimeSpectrum.asIdeal h
      apply U.property.fromSpec.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, he]
      exact heq
    · by_contra! h
      apply hz'
      rw [← σ.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
      change V.property.fromSpec Q ∈ σ.ker.support
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hzV,
        Scheme.mem_zeroLocus_iff]
      intro u hu hbu
      have hu' : Q ∈ PrimeSpectrum.basicOpen u := by
        rw [← V.property.fromSpec_preimage_basicOpen]
        exact hbu
      exact hu' (h ⟨u,hu⟩)
  · intro a
    exact DFunLike.congr_fun hx a

/-- The actual coefficient inclusion on a nodal flat family over an affine
locally Noetherian base is injective on the original ring of every chart. -/
theorem actualNodalSectionIdeal_coefficient_injective [IsAffine S] [IsProper q]
    (hNodal : HasActualNodalFieldFibres q) (V : Y.affineOpens) :
    Function.Injective (idealDualCoefficientInclusion (σ.ker.ideal V)) := by
  apply actualSectionIdeal_coefficient_injective_over_affine q σ hσ ?_
    ⟨⊤,isAffineOpen_top _⟩ V (by simp)
  intro y
  let _ : Nonempty ↥(pullback q (S.fromSpecResidueField y)) :=
    inferInstanceAs (Nonempty ↥(q.fiber y))
  exact actualProperNodalFieldFibre_dimension_eq_one q hNodal (S.fromSpecResidueField y)

end WP.AlgebraicGeometry.MarkedCurves
