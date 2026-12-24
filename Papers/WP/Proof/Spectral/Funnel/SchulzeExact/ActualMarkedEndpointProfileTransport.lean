import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSourceCuspCatalogue
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingMarkedFrame

/-! At the marked pinched cusp the actual quotient cutoff reads the
physical reciprocal height in the same stable chart as the nearby waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWaistBorel WP.V5.Spectral.FunnelCuffProof
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
local instance : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0

private theorem original_pinched_cusp_word :
    ((originalPinchedCuspPrimitive.val : sourceGroup 0) : SL(2, ℝ)) =
      literalPinchingMarkedWord 0 := by
  change ((originalWordEquiv 0 (markedUnitBlock true) : sourceGroup 0) : SL(2, ℝ)) = _
  rw [originalWordEquiv_val,wordMatrix]
  simp [markedUnitBlock,blockElement,sourceHom,sourceGenerator,literalPinchingMarkedWord]

private theorem unipotent_inv (q : ℝ) : (unipotent q)⁻¹ = unipotent (-q) := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent q).val = (unipotent (-q)).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two,unipotent]

/-- The original pinched word has physical width one in the exact
endpoint frame, with the direction induced by its original marking. -/
theorem original_marked_endpoint_frame_period :
    inFrame literalPinchingEndpointFrame originalPinchedCuspPrimitive.val = -unipotent (-1) := by
  let P := literalPinchingEndpointFrame
  let A := (originalPinchedCuspPrimitive.val : SL(2, ℝ))
  have hDeck (h : (Real.exp (0 / 2)) ≠ 0) :
      pinchingUpperTriangularDeck (Real.exp (0 / 2)) h = unipotent 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pinchingUpperTriangularDeck,unipotent]
  have hDeckEq : (-(A⁻¹)) * P = P * unipotent 1 := by
    have h := literal_pinching_world_frame_conjugacy 0
    rw [literal_pinching_world_frame_zero,hDeck] at h
    rw [show A = literalPinchingMarkedWord 0 from original_pinched_cusp_word]
    exact h
  have hForm : inFrame P (-(A⁻¹)) = unipotent 1 := by
    unfold inFrame
    rw [mul_assoc,hDeckEq,← mul_assoc,inv_mul_cancel,one_mul]
  have hNeg : inFrame P (-(A⁻¹)) = -((inFrame P A)⁻¹) := by
    unfold inFrame
    rw [mul_neg,neg_mul]
    congr 1
    group
  have h := congrArg (fun q : SL(2, ℝ) => -(q⁻¹)) (hNeg.symm.trans hForm)
  change -((-((inFrame P A)⁻¹))⁻¹) = -((unipotent 1)⁻¹) at h
  rw [specialLinear_inv_neg,inv_inv,neg_neg,unipotent_inv] at h
  exact h

/-- The marked original class frame and stable endpoint frame are
related by a genuine deck translate and preserve physical height. -/
theorem original_marked_endpoint_frame_class_readout :
    let Γ := sourceGroup 0
    let a := originalPinchedCuspPrimitive
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
    let P := literalPinchingEndpointFrame
    ∃ (g : Γ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
      ∀ x : ℍ, (Q⁻¹ • x).im = (P⁻¹ • x).im ∧
        (Q⁻¹ • x).re = (-1 * σ) * (P⁻¹ • x).re +
          (Q⁻¹ • (P • UpperHalfPlane.I)).re := by
  intro Γ a c P
  obtain ⟨g,σ,hσ,hQ⟩ := group_parabolic_unit_frame Γ c a rfl
  let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
  let J := Q⁻¹ * P
  let E : ℍ ≃ᵢ ℍ := ⟨(Homeomorph.smul J).toEquiv,isometry_smul ℍ J⟩
  have hE (x : ℍ) : E x = Q⁻¹ • (P • x) := by
    change (Q⁻¹ * P) • x = _
    exact mul_smul _ _ _
  have hP (x : ℍ) : a.val • (P • x) = P • ((-1 : ℝ) +ᵥ x) := by
    change (a.val : SL(2, ℝ)) • (P • x) = _
    simpa only [zpow_one,Int.cast_one,one_mul] using framed_parabolic_zpow P a.val (-1)
      (Or.inr original_marked_endpoint_frame_period) (1 : ℤ) x
  have hQ' (x : ℍ) : Q⁻¹ • (a.val • x) = σ +ᵥ (Q⁻¹ • x) := by
    have h := hQ (Q⁻¹ • x)
    change a.val • (Q • (Q⁻¹ • x)) = Q • (σ +ᵥ (Q⁻¹ • x)) at h
    rw [smul_inv_smul] at h
    rw [h,inv_smul_smul]
  have hT (x : ℍ) : E ((-1 : ℝ) +ᵥ x) = σ +ᵥ E x := by
    rw [hE,hE,← hP,hQ']
  refine ⟨g,σ,hσ,fun x => ?_⟩
  have h := normal_cusp_lift_coordinates E (-1) σ (Or.inr rfl) hσ hT (P⁻¹ • x)
  simpa only [hE,smul_inv_smul] using h

/-- Any actual normalized cutoff on the marked endpoint class has the
same height profile in the literal stable area chart, independently of
which squared cutoff is used for the operator factorization. -/
theorem original_marked_endpoint_cutoff_stable_area
    (ε : ℝ) (hε : 0 < ε) (χQ : OrbitSurface (sourceGroup 0) → ℝ) (f : ℝ → ℝ)
    (a t : ℝ) (ha : 0 < a) (hA : uniformHeight ε < a⁻¹) :
    let Γ := sourceGroup 0
    let c : ParabolicCuspClass Γ :=
      Quotient.mk (parabolicCuspSetoid Γ) originalPinchedCuspPrimitive
    (∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val ε,
      χQ (OrbitSurface.projection Γ x) = f (((classUnitFrame Γ c)⁻¹ • x).im)) →
    χQ (OrbitSurface.projection Γ (literalPinchingWorldPoint 0 a t le_rfl ha)) = f a⁻¹ := by
  intro Γ c hχ
  obtain ⟨g,σ,_,hRead⟩ := original_marked_endpoint_frame_class_readout
  let P := literalPinchingEndpointFrame
  let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
  let y : ℍ := ⟨⟨t,a⁻¹⟩,inv_pos.mpr ha⟩
  let x := P • y
  let z : ℍ := g⁻¹ • x
  have hHeight : ((classUnitFrame Γ c)⁻¹ • z).im = a⁻¹ := by
    change ((classUnitFrame Γ c)⁻¹ • ((g : SL(2, ℝ))⁻¹ • (P • y))).im = _
    rw [← mul_smul,← mul_inv_rev]
    have h := (hRead x).1
    change (Q⁻¹ • (P • y)).im = (P⁻¹ • (P • y)).im at h
    rwa [inv_smul_smul] at h
  have hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val ε :=
    (classUnitFrame_displacement_iff Γ c z ε hε).mpr (by rwa [hHeight])
  have hProjection : OrbitSurface.projection Γ z = OrbitSurface.projection Γ x :=
    OrbitSurface.projection_smul Γ g⁻¹ x
  rw [literal_pinching_world_point_zero]
  change χQ (OrbitSurface.projection Γ x) = _
  rw [← hProjection,hχ z hz,hHeight]

end WP.V5.Spectral.SchulzeExact
