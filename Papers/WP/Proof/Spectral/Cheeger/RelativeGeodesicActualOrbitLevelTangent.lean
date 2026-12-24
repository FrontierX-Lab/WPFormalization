import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualLevelDeckTangent
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientLevelLifts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! The canonical ambient level vector in the original orbit charts. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual orbit projection read in the ambient real plane. -/
def originalComplexOrbitProjection (z : ℂ) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] theorem originalComplexOrbitProjection_apply (z : ℍ) :
    originalComplexOrbitProjection Γ (z : ℂ) = OrbitSurface.projection Γ z := by
  rw [originalComplexOrbitProjection, UpperHalfPlane.ofComplex_apply]

/-- The ambient coordinate projection is smooth at every original
upper-half-plane point. -/
theorem originalComplexOrbitProjection_contMDiffAt (z : ℂ)
    (hz : z ∈ ActualPDE.upperHalfPlaneSet) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (originalComplexOrbitProjection Γ) z := by
  have h := (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex z)).comp z
    (UpperHalfPlane.contMDiffAt_ofComplex (show 0 < z.im from hz))
  exact (real_contMDiffAt_of_complex h).of_le le_top

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem originalComplexOrbitProjection_comp_deck (γ : Γ) (z : ℍ) :
    (originalComplexOrbitProjection Γ ∘ mobiusComplex (γ : SL(2, ℝ))) =ᶠ[𝓝 (z : ℂ)]
      originalComplexOrbitProjection Γ := by
  have hOpen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hOpen.mem_nhds z.im_pos] with v hv
  let w : ℍ := ⟨v, hv⟩
  change originalComplexOrbitProjection Γ (mobiusComplex (γ : SL(2, ℝ)) (w : ℂ)) =
    originalComplexOrbitProjection Γ (w : ℂ)
  have he : mobiusComplex (γ : SL(2, ℝ)) (w : ℂ) = ((γ • w : ℍ) : ℂ) := by
    rw [mobiusComplex, UpperHalfPlane.ofComplex_apply]
    rfl
  rw [he, originalComplexOrbitProjection_apply, originalComplexOrbitProjection_apply]
  exact OrbitSurface.projection_smul Γ γ w

private theorem originalComplexOrbitProjection_mfderiv_deck (γ : Γ) (z : ℍ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (originalComplexOrbitProjection Γ) ((γ • z : ℍ) : ℂ)).comp
      (fderiv ℝ (mobiusComplex (γ : SL(2, ℝ))) (z : ℂ)) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (originalComplexOrbitProjection Γ) (z : ℂ) := by
  let P := originalComplexOrbitProjection Γ
  let M := mobiusComplex (γ : SL(2, ℝ))
  have hM : AnalyticAt ℂ M (z : ℂ) := UpperHalfPlane.analyticAt_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (by simp) z
  have hMZ : M (z : ℂ) = ((γ • z : ℍ) : ℂ) := by
    dsimp only [M, mobiusComplex]
    rw [UpperHalfPlane.ofComplex_apply]
    rfl
  have hp := (originalComplexOrbitProjection_contMDiffAt Γ _ (γ • z).im_pos)
    |>.mdifferentiableAt (by simp)
  have hm := (hM.differentiableAt.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt
  have hq : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (M (z : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ((γ • z : ℍ) : ℂ)) := by
    rw [hMZ]
    exact hp.hasMFDerivAt
  exact ((hq.comp (z : ℂ) hm).congr_of_eventuallyEq_abuse
    (originalComplexOrbitProjection_comp_deck Γ γ z).symm).mfderiv.symm

/-- The Poincaré-oriented tangent of an ambient smooth scalar, pushed
through the original orbit projection at the supplied lift. -/
def originalOrbitLevelTangentAtLift (F : OrbitSurface Γ → ℝ) (z : ℍ) :
    TangentSpace 𝓘(ℝ, ℂ) (OrbitSurface.projection Γ z) :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (originalComplexOrbitProjection Γ) (z : ℂ)
    (actualPoincareLevelTangent (F ∘ originalComplexOrbitProjection Γ) z)

/-- The tangent pushed down from the actual scalar is independent of the lift. -/
theorem originalOrbitLevelTangentAtLift_smul (F : OrbitSurface Γ → ℝ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) (γ : Γ) (z : ℍ) :
    (originalOrbitLevelTangentAtLift Γ F (γ • z) : ℂ) =
      originalOrbitLevelTangentAtLift Γ F z := by
  let f := F ∘ originalComplexOrbitProjection Γ
  have hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet := by
    intro w hw
    exact ((hF _).comp w (originalComplexOrbitProjection_contMDiffAt Γ w hw)).contDiffAt
      |>.contDiffWithinAt
  have hT := actualPoincareLevelTangent_deck Γ univ (by simp) f hf
    (by
      intro a w _
      change F (originalComplexOrbitProjection Γ ((a • w : ℍ) : ℂ)) =
        F (originalComplexOrbitProjection Γ (w : ℂ))
      rw [originalComplexOrbitProjection_apply, originalComplexOrbitProjection_apply,
        OrbitSurface.projection_smul]) γ z (mem_univ _)
  have hD := originalComplexOrbitProjection_mfderiv_deck Γ γ z
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (originalComplexOrbitProjection Γ) ((γ • z : ℍ) : ℂ)
      (actualPoincareLevelTangent f (γ • z : ℍ)) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (originalComplexOrbitProjection Γ) (z : ℂ)
      (actualPoincareLevelTangent f z)
  rw [← hT]
  exact DFunLike.congr_fun hD _

/-- At each point the local orbit inverse recovers the chosen original lift. -/
theorem originalOrbitLevelTangentAtLift_eq_of_projection_eq (F : OrbitSurface Γ → ℝ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) {z w : ℍ}
    (h : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w) :
    (originalOrbitLevelTangentAtLift Γ F w : ℂ) =
      originalOrbitLevelTangentAtLift Γ F z := by
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp h
  rw [← hγ, originalOrbitLevelTangentAtLift_smul Γ F hF]

/-- The original orbit tangent is obtained by pushing forward through
any chosen local-inverse lift. -/
def originalOrbitLevelTangent (F : OrbitSurface Γ → ℝ) (q : OrbitSurface Γ) :
    TangentSpace 𝓘(ℝ, ℂ) q :=
  originalOrbitLevelTangentAtLift Γ F (OrbitSurface.representative Γ q)

private lemma originalLevelOrbitInverse_contMDiffAt_coe (a : ℍ) {q : OrbitSurface Γ}
    (hq : q ∈ (OrbitSurface.localInverse Γ a).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun p : OrbitSurface Γ => ((OrbitSurface.localInverse Γ a p : ℍ) : ℂ)) q := by
  let l := OrbitSurface.localInverse Γ a
  have hLoc := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hq)).of_le
    (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hCoe := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe (l q))).of_le
    (show (∞ : ℕ∞ω) ≤ ω from le_top)
  exact hCoe.comp q hLoc

/-- The original level tangent is a globally smooth section on the actual
ambient hyperbolic orbit surface. -/
theorem originalOrbitLevelTangent_contMDiff (F : OrbitSurface Γ → ℝ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨q, originalOrbitLevelTangent Γ F q⟩ :
        TangentBundle 𝓘(ℝ, ℂ) (OrbitSurface Γ))) := by
  intro q
  obtain ⟨a, ha⟩ := originalAmbientLevelLift_cover Γ q
  let l := OrbitSurface.localInverse Γ a
  let k (p : OrbitSurface Γ) : ℂ := (l p : ℍ)
  let P := originalComplexOrbitProjection Γ
  let f := F ∘ P
  let v := actualPoincareLevelTangent f
  let U := ActualPDE.upperHalfPlaneSet
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U := fun z hz =>
    (originalComplexOrbitProjection_contMDiffAt Γ z hz).contMDiffWithinAt
  have hk := originalLevelOrbitInverse_contMDiffAt_coe Γ a ha
  have hf : ContDiffAt ℝ ∞ f (k q) :=
    ((hF _).comp (k q)
      (originalComplexOrbitProjection_contMDiffAt Γ (k q) (l q).im_pos)).contDiffAt
  have hv := actualPoincareLevelTangent_contDiffAt f (k q) hf
  let B (w : ℂ) : TangentBundle 𝓘(ℝ, ℂ) ℂ := ⟨w, v w⟩
  let pair (w : ℂ) : ModelProd ℂ ℂ := (w, v w)
  have hPair : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ pair (k q) := by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id.prodMk hv.continuousAt, ?_⟩
    simpa only [mfld_simps, chartAt_self_eq, pair] using
      (contDiffAt_id.prodMk hv).contDiffWithinAt (s := Set.univ)
  have hB : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ B (k q) := by
    change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm ∘ pair) (k q)
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt.comp
      (k q) hPair
  have hT : ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent ∞
      (tangentMapWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P U) (B (k q)) := by
    apply (hP.contMDiffOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
      (B (k q)) (l q).im_pos).contMDiffAt
    exact (hU.preimage (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ)))) |>.mem_nhds (l q).im_pos
  apply (hT.comp q (hB.comp q hk)).congr_of_eventuallyEq
  filter_upwards [l.open_source.mem_nhds ha] with p hp
  have hπ : OrbitSurface.projection Γ (l p) = p := by
    simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hp
  have hm := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
    (f := P) (hU.mem_nhds (show (l p : ℍ).im > 0 from (l p).im_pos))
  have hqπ := OrbitSurface.representative_rightInverse Γ p
  have hvEq := originalOrbitLevelTangentAtLift_eq_of_projection_eq Γ F hF (hqπ.trans hπ.symm)
  apply Bundle.TotalSpace.ext (by
    change p = P (k p)
    rw [show P (k p) = OrbitSurface.projection Γ (l p) from
      originalComplexOrbitProjection_apply Γ (l p), hπ])
  apply heq_of_eq
  change (originalOrbitLevelTangent Γ F p : ℂ) =
    (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P U (k p)) (v (k p))
  rw [hm]
  exact hvEq.symm

end WP.Spectral.RelativeGeodesic
