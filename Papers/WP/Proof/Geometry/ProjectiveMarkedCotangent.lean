import Papers.WP.Proof.Geometry.ProjectiveMarkedCotangentCoordinates
import Papers.WP.Proof.Geometry.ProjectiveMarkedVerticalBundle

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Bundle Set Topology
open scoped Manifold ContDiff Bundle

/-- The continuous dual of the actual relative tangent line along a global marked section. -/
abbrev MarkedCotangent (a : Fin 4) (b : PLine) :=
  MarkedVerticalTangent a b →L[ℂ] Bundle.Trivial PLine ℂ b

abbrev MarkedCotangentTotal (a : Fin 4) := TotalSpace (ℂ →L[ℂ] ℂ) (MarkedCotangent a)

/-- The standard dual-bundle topology, constructed from the actual vertical bundle. -/
instance markedCotangentTopologicalSpace (a : Fin 4) : TopologicalSpace (MarkedCotangentTotal a) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℂ)
    ℂ (MarkedVerticalTangent a) ℂ (Bundle.Trivial PLine ℂ)

abbrev markedCotangent_fiberBundle (a : Fin 4) :
    FiberBundle (ℂ →L[ℂ] ℂ) (MarkedCotangent a) := inferInstance

theorem markedCotangent_vectorBundle (a : Fin 4) :
    VectorBundle ℂ (ℂ →L[ℂ] ℂ) (MarkedCotangent a) := inferInstance

theorem markedCotangent_analyticBundle (a : Fin 4) :
    ContMDiffVectorBundle ω (ℂ →L[ℂ] ℂ) (MarkedCotangent a) 𝓘(ℂ) := inferInstance

theorem markedCotangent_actual_fiber (a : Fin 4) (b : PLine) :
    MarkedCotangent a b =
      ((mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) fourPointParameter (fourPointSection a b)).ker →L[ℂ] ℂ) := rfl

theorem markedCotangent_model_finrank : Module.finrank ℂ (ℂ →L[ℂ] ℂ) = 1 := by
  rw [complexDualModelEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem markedCotangent_finrank (a : Fin 4) (b : PLine) :
    Module.finrank ℂ (MarkedCotangent a b) = 1 := markedCotangentFiber_finrank a b

instance markedVerticalTrivialization_memAtlas (a : Fin 4) (i : Fin 3) :
    MemTrivializationAtlas (markedVerticalTrivialization a i) := ⟨⟨i,rfl⟩⟩

def markedCotangentTrivialization (a : Fin 4) (i : Fin 3) :
    Trivialization (ℂ →L[ℂ] ℂ) (TotalSpace.proj : MarkedCotangentTotal a → PLine) :=
  (markedVerticalTrivialization a i).continuousLinearMap (RingHom.id ℂ)
    (trivializationAt ℂ (Bundle.Trivial PLine ℂ) ((0 : ℂ) : PLine))

instance markedCotangentTrivialization_memAtlas (a : Fin 4) (i : Fin 3) :
    MemTrivializationAtlas (markedCotangentTrivialization a i) :=
  inferInstanceAs (MemTrivializationAtlas
    ((markedVerticalTrivialization a i).continuousLinearMap (RingHom.id ℂ)
      (trivializationAt ℂ (Bundle.Trivial PLine ℂ) ((0 : ℂ) : PLine))))

theorem markedCotangentTrivialization_baseSet (a : Fin 4) (i : Fin 3) :
    (markedCotangentTrivialization a i).baseSet = range (basePatch i) :=
  inter_univ _

theorem markedVerticalTrivialization_symmL (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (z : ℂ) :
    (markedVerticalTrivialization a i).symmL ℂ b z =
      (markedVerticalCoordinateAt a i b hb).symm z := by
  classical
  rw [Trivialization.symmL_apply _ hb, Trivialization.symm_apply _ hb]
  change (if h : b ∈ range (basePatch i) then
    (markedVerticalCoordinateAt a i b h).symm z else 0) = _
  rw [dite_eq_left hb]

/-- The explicit covector coordinate is exactly the coordinate in the constructed Hom atlas. -/
theorem markedCotangentTrivialization_coordinate (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (α : MarkedCotangent a b) :
    complexDualModelEquiv ((markedCotangentTrivialization a i) ⟨b,α⟩).2 =
      markedCotangentCoordinateAt a i b hb α := by
  rw [complexDualModelEquiv_apply]
  change ((Bundle.Trivial.trivialization PLine ℂ).continuousLinearMapAt ℂ b)
    (α ((markedVerticalTrivialization a i).symmL ℂ b 1)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, markedVerticalTrivialization_symmL]
  rfl

theorem markedCotangentTrivialization_analyticOn (a : Fin 4) (i : Fin 3) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (markedCotangentTrivialization a i) (markedCotangentTrivialization a i).source :=
  (markedCotangentTrivialization a i).contMDiffOn

theorem markedKernelTransition_eq_scalar (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j)) :
    markedKernelTransition a i j b = markedVerticalTransitionScalar a i j b hi hj := by
  classical
  rw [markedKernelTransition_actual a i j b hi,
    markedVerticalChartCoordinate_eq a j (markedVerticalChartInverse a i (b,1)) hj]
  change markedVerticalCoordinateAt a j b hj
    (if h : b ∈ range (basePatch i) then (markedVerticalCoordinateAt a i b h).symm 1 else 0) = _
  rw [dite_eq_left hi]
  rfl

theorem markedCotangent_scalar_transition_analytic (a : Fin 4) (i j : Fin 3) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun b => (markedKernelTransition a i j b)⁻¹)
      (range (basePatch i) ∩ range (basePatch j)) := by
  intro b hb
  have hnz : markedKernelTransition a i j b ≠ 0 := by
    rw [markedKernelTransition_eq_scalar a i j b hb.1 hb.2]
    exact markedVerticalTransitionScalar_ne_zero a i j b hb.1 hb.2
  exact (contDiffAt_inv ℂ hnz).contMDiffAt.comp_contMDiffWithinAt b
    (markedKernelTransition_analyticOn a i j b hb)

/-- This is the same relative cotangent quotient, not an independently chosen line. -/
def markedCotangent_relativeQuotient (a : Fin 4) (b : PLine) :
    (MarkedAmbientCotangentFiber a b ⧸ (markedBaseCotangentPullback a b).range) ≃ₗ[ℂ]
      MarkedCotangent a b := markedRelativeCotangentQuotientEquiv a b

theorem markedCotangent_relativeQuotient_mk (a : Fin 4) (b : PLine)
    (α : MarkedAmbientCotangentFiber a b) :
    markedCotangent_relativeQuotient a b (Submodule.Quotient.mk α) =
      α.comp (fourPointVerticalTangent (fourPointSection a b)).subtypeL := rfl

theorem markedCotangent_pairing_analytic (a : Fin 4)
    (α : (b : PLine) → MarkedCotangent a b) (v : (b : PLine) → MarkedVerticalTangent a b)
    (hα : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (fun b => (⟨b, α b⟩ : MarkedCotangentTotal a)))
    (hv : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun b => (⟨b, v b⟩ : MarkedVerticalTotal a))) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun b => α b (v b)) := by
  have hp := hα.clm_bundle_apply hv
  exact ((trivializationAt ℂ (Bundle.Trivial PLine ℂ) ((0 : ℂ) : PLine)).contMDiff_iff
    (fun _ => mem_univ _)).mp hp |>.2

/-- Each tangent vector is determined by its pairing with the genuine cotangent fiber. -/
theorem markedCotangent_separates_tangents (a : Fin 4) (b : PLine)
    (v w : MarkedVerticalTangent a b)
    (h : ∀ α : MarkedCotangent a b, α v = α w) : v = w := by
  obtain ⟨i,hi⟩ := basePatch_cover b
  apply (markedVerticalCoordinateAt a i b hi).injective
  exact h (markedVerticalCoordinateAt a i b hi).toContinuousLinearMap

end WP.Geometry.ProjectiveNodal
