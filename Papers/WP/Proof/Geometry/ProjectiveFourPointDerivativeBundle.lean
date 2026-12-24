import Papers.WP.Proof.Geometry.ProjectiveFourPointDifferential

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Bundle Set Topology ContinuousLinearMap
open scoped Manifold ContDiff Bundle

/-- The actual parameter differential, read in fixed local tangent trivializations. -/
def markedDifferentialInCoordinates (a : Fin 4) (b₀ b : PLine) : (ℂ × ℂ) →L[ℂ] ℂ :=
  inTangentCoordinates 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (fourPointSection a)
    (fun b => fourPointParameter (fourPointSection a b))
    (fun b => fourPointParameterDifferential (fourPointSection a b)) b₀ b

theorem markedDifferentialInCoordinates_analyticAt (a : Fin 4) (b : PLine) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, (ℂ × ℂ) →L[ℂ] ℂ) ω (markedDifferentialInCoordinates a b) b := by
  have hf : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, ℂ × ℂ)) 𝓘(ℂ) ω
      (fun q : PLine × FourPointTotal => fourPointParameter q.2) (b, fourPointSection a b) :=
    (fourPointParameter_analytic.comp contMDiff_snd) _
  exact ContMDiffAt.mfderiv (fun _ : PLine => fourPointParameter) (fourPointSection a)
    hf (fourPointSection_analytic a b) (by simp)

abbrev MarkedDifferentialHom (a : Fin 4) (b : PLine) :=
  MarkedAmbientTangent a b →L[ℂ] TangentSpace 𝓘(ℂ) b

instance markedDifferentialHomTopology (a : Fin 4) :
    TopologicalSpace (TotalSpace ((ℂ × ℂ) →L[ℂ] ℂ) (MarkedDifferentialHom a)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℂ)
    (ℂ × ℂ) (MarkedAmbientTangent a) ℂ (TangentSpace 𝓘(ℂ) : PLine → Type)

abbrev markedDifferentialHom_fiberBundle (a : Fin 4) :
    FiberBundle ((ℂ × ℂ) →L[ℂ] ℂ) (MarkedDifferentialHom a) := inferInstance

theorem markedDifferentialHom_analyticBundle (a : Fin 4) :
    ContMDiffVectorBundle ω ((ℂ × ℂ) →L[ℂ] ℂ) (MarkedDifferentialHom a) 𝓘(ℂ) := inferInstance

def markedDifferentialSection (a : Fin 4) (b : PLine) :
    TotalSpace ((ℂ × ℂ) →L[ℂ] ℂ) (MarkedDifferentialHom a) :=
  ⟨b, fourPointParameterDifferential (fourPointSection a b)⟩

theorem markedPullback_symmL (a : Fin 4) (b₀ b : PLine) :
    (trivializationAt (ℂ × ℂ) (MarkedAmbientTangent a) b₀).symmL ℂ b =
      (trivializationAt (ℂ × ℂ) (TangentSpace 𝓘(ℂ, ℂ × ℂ) : FourPointTotal → Type)
        (fourPointSection a b₀)).symmL ℂ (fourPointSection a b) := by
  apply ContinuousLinearMap.ext
  intro v
  let e := trivializationAt (ℂ × ℂ) (TangentSpace 𝓘(ℂ, ℂ × ℂ) : FourPointTotal → Type)
    (fourPointSection a b₀)
  by_cases hb : fourPointSection a b ∈ e.baseSet
  · have hp : b ∈ (trivializationAt (ℂ × ℂ) (MarkedAmbientTangent a) b₀).baseSet := hb
    have hm : (trivializationAt (ℂ × ℂ) (MarkedAmbientTangent a) b₀).symm b v =
        e.symm (fourPointSection a b) v := by
      rw [Trivialization.symm_apply _ hp]
      rfl
    exact (Trivialization.symmL_apply _ hp v).trans
      (hm.trans (Trivialization.symmL_apply e hb v).symm)
  · have hp : b ∉ (trivializationAt (ℂ × ℂ) (MarkedAmbientTangent a) b₀).baseSet := hb
    exact (Trivialization.symmL_apply_of_notMem _ hp v).trans
      (Trivialization.symmL_apply_of_notMem e hb v).symm

def baseTangentCoordinateMap (b₀ b : PLine) : ℂ →L[ℂ] ℂ :=
  (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : PLine → Type) b₀).continuousLinearMapAt ℂ b

def totalTangentCoordinateInverse (p₀ p : FourPointTotal) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (trivializationAt (ℂ × ℂ) (TangentSpace 𝓘(ℂ, ℂ × ℂ) : FourPointTotal → Type) p₀).symmL ℂ p

def markedTangentCoordinateInverse (a : Fin 4) (b₀ b : PLine) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (trivializationAt (ℂ × ℂ) (MarkedAmbientTangent a) b₀).symmL ℂ b

def markedDifferentialMatrix (a : Fin 4) (b : PLine) : (ℂ × ℂ) →L[ℂ] ℂ :=
  fourPointParameterDifferential (fourPointSection a b)

theorem markedDifferentialSection_coordinates (a : Fin 4) (b₀ b : PLine) :
    inCoordinates (ℂ × ℂ) (MarkedAmbientTangent a) ℂ (TangentSpace 𝓘(ℂ) : PLine → Type)
      b₀ b b₀ b (markedDifferentialSection a b).2 = markedDifferentialInCoordinates a b₀ b := by
  change (baseTangentCoordinateMap b₀ b).comp
      ((markedDifferentialMatrix a b).comp (markedTangentCoordinateInverse a b₀ b)) =
    (baseTangentCoordinateMap (fourPointParameter (fourPointSection a b₀))
      (fourPointParameter (fourPointSection a b))).comp
      ((markedDifferentialMatrix a b).comp
        (totalTangentCoordinateInverse (fourPointSection a b₀) (fourPointSection a b)))
  rw [fourPointParameter_section a b₀, fourPointParameter_section a b]
  exact congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) =>
    (baseTangentCoordinateMap b₀ b).comp ((markedDifferentialMatrix a b).comp L))
    (markedPullback_symmL a b₀ b)

theorem markedDifferentialSection_analytic (a : Fin 4) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, (ℂ × ℂ) →L[ℂ] ℂ)) ω (markedDifferentialSection a) := by
  intro b
  apply (contMDiffAt_hom_bundle (markedDifferentialSection a)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, (ℂ × ℂ) →L[ℂ] ℂ) ω
    (fun x => inCoordinates (ℂ × ℂ) (MarkedAmbientTangent a) ℂ
      (TangentSpace 𝓘(ℂ) : PLine → Type) b x b x (markedDifferentialSection a x).2) b
  simpa only [markedDifferentialSection_coordinates] using markedDifferentialInCoordinates_analyticAt a b

end WP.Geometry.ProjectiveNodal
