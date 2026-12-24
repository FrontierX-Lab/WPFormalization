import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspDiskMap
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallCapFactor
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.CenterUpstairs

/-! The normalized physical cap chart transport agrees with the actual old
lift on the entire punctured overlap, with the true original chart phases. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspEuclideanArea

private def slIsometry (a : SL(2,ℝ)) : ℍ ≃ᵢ ℍ where
  toEquiv := ⟨fun z => a • z,fun z => a⁻¹ • z,inv_smul_smul a,smul_inv_smul a⟩
  isometry_toFun := isometry_smul ℍ a

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance cuspChartFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance cuspChartFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance cuspChartSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance cuspChartSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- A matched actual primitive cusp action extends across the original
corresponding center by a single rotation, or rotation and reflection, in
the actual stock disk charts. The assertion holds on the full upstairs
punctured overlap, including every height above the stock cutoff. -/
theorem actual_cusp_chart_transport_of_matched_primitive
    (E : ℍ ≃ᵢ ℍ) (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (a : primitiveParabolics C.lift.group) (b : primitiveParabolics D.lift.group)
    (ha : Quotient.mk (parabolicCuspSetoid C.lift.group) a = sourceCuspEquiv C j)
    (hb : Quotient.mk (parabolicCuspSetoid D.lift.group) b = sourceCuspEquiv D k)
    (hDeck : ∀ z : ℍ, E (a.val • z) = b.val • E z) :
    ∃ (g : C.lift.group) (h : D.lift.group) (d : ℂ), ‖d‖ = 1 ∧
      let P := (g : SL(2,ℝ)) * C.atlas.scaling j
      let Q := (h : SL(2,ℝ)) * D.atlas.scaling k
      let S (z : ℍ) := centerFilledChart C.lift.group (sourceCuspEquiv C j)
        (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z))
      let T (z : ℍ) := centerFilledChart D.lift.group (sourceCuspEquiv D k)
        (oldPoint D.lift.group (OrbitSurface.projection D.lift.group (E z)))
      (∀ z : ℍ, (Q⁻¹ • E z).im = (P⁻¹ • z).im) ∧
      (∀ z : ℍ, dist z (a.val • z) = 2 * Real.arsinh (1 / (2 * (P⁻¹ • z).im))) ∧
      ((∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im → T z = d * S z) ∨
       (∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im → T z = d * (starRingEnd ℂ) (S z))) := by
  obtain ⟨g,σ,hσ,hP⟩ := original_labelled_parabolic_frame C j a ha
  obtain ⟨h,τ,hτ,hQ⟩ := original_labelled_parabolic_frame D k b hb
  let P := (g : SL(2,ℝ)) * C.atlas.scaling j
  let Q := (h : SL(2,ℝ)) * D.atlas.scaling k
  let F := ((slIsometry P).trans E).trans (slIsometry Q).symm
  have hF (w : ℍ) : F w = Q⁻¹ • E (P • w) := rfl
  have hQ' (w : ℍ) : Q⁻¹ • (b.val • w) = τ +ᵥ (Q⁻¹ • w) := by
    have hh := hQ (Q⁻¹ • w)
    change b.val • (Q • (Q⁻¹ • w)) = Q • (τ +ᵥ (Q⁻¹ • w)) at hh
    rw [smul_inv_smul] at hh
    rw [hh,inv_smul_smul]
  have hTrans (w : ℍ) : F (σ +ᵥ w) = τ +ᵥ F w := by
    rw [hF,hF,← show a.val • (P • w) = P • (σ +ᵥ w) from hP w,hDeck,hQ']
  have hFH (z : ℍ) : F (P⁻¹ • z) = Q⁻¹ • E z := by rw [hF,smul_inv_smul]
  have hHeight (z : ℍ) : (Q⁻¹ • E z).im = (P⁻¹ • z).im := by
    rw [← hFH]
    exact (normal_cusp_lift_coordinates F σ τ hσ hτ hTrans (P⁻¹ • z)).1
  have hDisp (z : ℍ) : dist z (a.val • z) = 2 * Real.arsinh (1 / (2 * (P⁻¹ • z).im)) := by
    have hAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let w := P⁻¹ • z
    have hw : P • w = z := smul_inv_smul _ _
    rw [← hw,show a.val • (P • w) = P • (σ +ᵥ w) from hP w,
      (isometry_smul ℍ P).dist_eq,horizontal_displacement,hAbs,inv_smul_smul]
  obtain ⟨d,hd,hDisk⟩ := normal_cusp_lift_disk_coordinates F σ τ hσ hτ hTrans
  obtain ⟨u,hu,hCU⟩ := source_center_coordinate_all_decks C j
  obtain ⟨v,hv,hDV⟩ := source_center_coordinate_all_decks D k
  have huNe : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hCue (z : ℍ) (hz : uniformHeight fillCut < (P⁻¹ • z).im) := (hCU g z hz).1
  have hDue (z : ℍ) (hz : uniformHeight fillCut < (P⁻¹ • z).im) :=
    (hDV h (E z) (by rwa [show (((h : SL(2,ℝ))*D.atlas.scaling k)⁻¹ • E z).im = _ from hHeight z])).1
  have hExp (A : SL(2,ℝ)) (z : ℍ) : upstairsCuspQ A 1 z = expDisk (A⁻¹ • z : ℍ) := by
    simp only [upstairsCuspQ,expDisk,abs_one]
  rcases hDisk with hDirect | hReflect
  · refine ⟨g,h,d*v/u,by rw [norm_div,norm_mul,hd,hv,hu,one_mul,div_one],hHeight,hDisp,Or.inl ?_⟩
    intro z hz
    dsimp only
    have hRe := hDirect (P⁻¹ • z)
    rw [hFH,← hExp P z,← hExp Q (E z)] at hRe
    rw [hCue z hz,hDue z hz,hRe]
    field_simp [huNe]
    ring
  · have huNe' : (starRingEnd ℂ) u ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj,hu]; norm_num)
    refine ⟨g,h,d*v/(starRingEnd ℂ) u,
      by rw [norm_div,norm_mul,Complex.norm_conj,hd,hv,hu,one_mul,div_one],hHeight,hDisp,Or.inr ?_⟩
    intro z hz
    dsimp only
    have hRe := hReflect (P⁻¹ • z)
    rw [hFH,← hExp P z,← hExp Q (E z)] at hRe
    rw [hCue z hz,hDue z hz,hRe,map_mul]
    field_simp [huNe']
    ring

end WP.V5.Spectral.ActualFilledNormal
