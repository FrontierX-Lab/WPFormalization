import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenRegularBoundary

/-! The actual Green gradient norm on the punctured quotient. The same
ordinary Poincare cotangent density used in the native weak energy descends
locally, so a singularity at the pole poses no global smoothness requirement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))

/-- The original hyperbolic field magnitude at non-pole domain points,
with exterior points assigned zero. -/
def greenGradientNorm : OrbitSurface Γ → ℝ := by
  classical
  let F : ℍ → ℝ := fun z => if OrbitSurface.projection Γ z ∈ U \ {o}
    then Real.sqrt (complexGradientDensity (realComplexLift Γ u) z) else 0
  refine OrbitSurface.descend Γ F ?_
  intro γ z
  show F (γ • z) = F z
  dsimp only [F]
  rw [OrbitSurface.projection_smul]
  split
  · rename_i hz
    congr 1
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    have hg : 0 < g.val.det := by simp [g]
    have hgz : OrbitSurface.projection Γ (γ • z) ∈ U \ {o} := by
      simpa only [OrbitSurface.projection_smul] using hz
    have hf : DifferentiableAt ℝ (realComplexLift Γ u) ((g • z : ℍ) : ℂ) :=
      (hHarmonic (γ • z) hgz).1.differentiableAt (by norm_num)
    have he := complexGradientDensity_moebius g hg z (realComplexLift Γ u) hf
    have hDer := (realComplexLift_deck_neighborhood Γ u γ z).fderiv_eq (𝕜 := ℝ)
    unfold complexGradientDensity at he ⊢
    rw [hDer] at he
    exact he.symm
  · rfl

theorem greenGradientNorm_projection (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U \ {o}) :
    greenGradientNorm Γ U o u hHarmonic (OrbitSurface.projection Γ z) =
      Real.sqrt (complexGradientDensity (realComplexLift Γ u) z) := by
  unfold greenGradientNorm
  rw [OrbitSurface.descend_projection, ite_eq_left hz]

/-- The physical magnitude is strictly positive on the actual regular level. -/
theorem greenGradientNorm_pos_on_regular (t : ℝ) (hReg : GreenRegularLevel Γ U o u t)
    (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) (hLevel : u q = t) :
    0 < greenGradientNorm Γ U o u hHarmonic q := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [greenGradientNorm_projection Γ U o u hHarmonic z hq]
  apply Real.sqrt_pos.2
  unfold complexGradientDensity
  let L := fderiv ℝ (realComplexLift Γ u) (z : ℂ)
  have hL : L ≠ 0 := hReg z hq hLevel
  refine mul_pos (sq_pos_of_pos z.im_pos) ?_
  change 0 < (L 1)^2 + (L Complex.I)^2
  by_cases h : L 1 = 0
  · have hn : L Complex.I ≠ 0 := fun he =>
      hL ((complex_partial_eq_zero_iff L).mp (by simp [h, he]))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

/-- Native local continuity is enough for the reciprocal gradient on a
compact regular level. The value at the singular pole need not be continuous. -/
theorem greenGradientNorm_continuousOn [DiscreteTopology Γ] (hU : IsOpen U) :
    ContinuousOn (greenGradientNorm Γ U o u hHarmonic) (U \ {o}) := by
  let O := U \ {o}
  let E := OrbitSurface.projection Γ ⁻¹' O
  let D := UpperHalfPlane.coe '' E
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hD : IsOpen D := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (hO.preimage (OrbitSurface.continuous_projection Γ))
  have hSmooth : ContDiffOn ℝ 1 (realComplexLift Γ u) D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((hHarmonic z hz).1.of_le (by norm_num)).contDiffWithinAt
  have hDiff : Continuous (fun z : E => fderiv ℝ (realComplexLift Γ u) ((z.val : ℍ) : ℂ)) :=
    (hSmooth.continuousOn_fderiv_of_isOpen hD le_rfl).comp_continuous
      (UpperHalfPlane.continuous_coe.comp continuous_subtype_val) (fun z => ⟨z.val, z.property, rfl⟩)
  have hNorm : Continuous (fun z : E => Real.sqrt (complexGradientDensity (realComplexLift Γ u) z.val)) :=
    Real.continuous_sqrt.comp (((UpperHalfPlane.continuous_im.comp continuous_subtype_val).pow 2).mul
      (((hDiff.clm_apply continuous_const).pow 2).add ((hDiff.clm_apply continuous_const).pow 2)))
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ((OrbitSurface.isOpenQuotientMap_projection Γ).restrictPreimage O).isQuotientMap.continuous_iff.mpr
  have hEq : (O.domRestrict (greenGradientNorm Γ U o u hHarmonic)) ∘
      O.restrictPreimage (OrbitSurface.projection Γ) =
      fun z : E => Real.sqrt (complexGradientDensity (realComplexLift Γ u) z.val) :=
    funext fun z => greenGradientNorm_projection Γ U o u hHarmonic z.val z.property
  rw [hEq]
  exact hNorm

end WP.V5.Local.ConformalWitness.AnchoredHull
