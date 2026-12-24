import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalWeakDeckCovector
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualDomainPieceEnergy

/-! Physical gradient representatives on the original domain quotient.
The local norm comparison uses actual finite injective-ball covers. -/

noncomputable section
set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)

/-- Literal measure for normalized weak gradients on the original domain fundamental piece. -/
def domainGradientMeasure : Measure ℍ := volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)

abbrev DomainGradientLp := Lp GradientPair 2 (domainGradientMeasure Γ C)

private theorem domain_scalar_gradient_aesm (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    {g : Plane → ℂ} (h : LocallyIntegrableOn g (planeInterior C) volume) :
    AEStronglyMeasurable (g ∘ planeCoordinates) (volume.restrict C) := by
  have hm := h.aestronglyMeasurable
  have hP := upperHalfPlane_ae_of_plane_ae <|
    (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hm.ae_eq_mk
  have hB := measure_eq_zero_iff_ae_notMem.mp (frontier_volume_zero C hgeo)
  have h' := hm.stronglyMeasurable_mk.measurable.comp measurableEmbedding_planeCoordinates.measurable
  apply h'.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_of_ae hP, ae_restrict_of_ae hB, ae_restrict_mem hc.measurableSet] with z hz hzB hzC
  have hzI : z ∈ interior C := by
    by_contra hn
    exact hzB ⟨subset_closure hzC,hn⟩
  exact (hz ⟨z.im_pos,hzI⟩).symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The two original derivative components give a measurable normalized cotangent on the domain. -/
theorem domain_normalized_gradient_aesm (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hI : (interior C).Nonempty) {u : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy) :
    AEStronglyMeasurable (normalizedWeakGradient gx gy) (volume.restrict C) := by
  have hY := UpperHalfPlane.continuous_im.aestronglyMeasurable (μ := volume.restrict C)
  have hC : Continuous (fun p : ℂ × ℂ => pair p.1 p.2) := by
    apply (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  exact hC.comp_aestronglyMeasurable
    ((hY.smul (domain_scalar_gradient_aesm C hc hgeo hw.2.1)).prodMk
      (hY.smul (domain_scalar_gradient_aesm C hc hgeo hw.2.2.1)))

/-- The original domain weak energy is exactly the L² norm of its normalized weak gradient. -/
theorem domainGradientEnergy_eq_lintegral (gx gy : Plane → ℂ) :
    domainGradientEnergy Γ C gx gy = ∫⁻ z, ENNReal.ofReal (‖normalizedWeakGradient gx gy z‖ ^ 2)
      ∂domainGradientMeasure Γ C := by
  simp only [domainGradientEnergy, domainGradientMeasure, norm_normalizedWeakGradient_sq, planeCoordinates]

/-- Finite actual weak energy provides an actual square-integrable derivative on the domain fundamental piece. -/
theorem domain_normalized_gradient_memLp (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hI : (interior C).Nonempty) {u : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hE : domainGradientEnergy Γ C gx gy < ∞) : MemLp (normalizedWeakGradient gx gy) 2 (domainGradientMeasure Γ C) := by
  have ha : AEStronglyMeasurable (normalizedWeakGradient gx gy) (domainGradientMeasure Γ C) :=
    (domain_normalized_gradient_aesm Γ C hc hgeo hI hw).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  apply (memLp_two_iff_integrable_sq_norm ha).mpr
  refine ⟨ha.norm.pow 2, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun z => sq_nonneg (‖normalizedWeakGradient gx gy z‖))).mpr ?_⟩
  rwa [← domainGradientEnergy_eq_lintegral Γ C]

set_option maxHeartbeats 1000000 in
/-- The local normalized derivative norm on any compact domain piece is
bounded by a fixed multiple of the exact original weak energy. -/
theorem domain_normalized_gradient_compact_bound (hInv : Invariant Γ C) (hc : IsClosed C)
    (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C) {S : Set ℍ}
    (hS : IsCompact S) (hSC : S ⊆ C) :
    ∃ N : ℕ, ∀ (u : Space Γ C → ℂ) (gx gy : Plane → ℂ),
      WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy →
      (∫⁻ z in S, ENNReal.ofReal (‖normalizedWeakGradient gx gy z‖ ^ 2)) ≤
        (N : ℝ≥0∞) * domainGradientEnergy Γ C gx gy := by
  classical
  choose r hr hi _ using OrbitSurface.exists_ball_projection_isometry_measurePreserving Γ
  let U (z : ℍ) := ball z (r z)
  have hcover : S ⊆ ⋃ z, U z := fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hr z)⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  refine ⟨t.card, fun u gx gy hw => ?_⟩
  let P (i : t) := S ∩ U i
  let f := fun z : ℍ => ENNReal.ofReal (‖normalizedWeakGradient gx gy z‖ ^ 2)
  have hsub : S ⊆ ⋃ i : t, P i := by
    intro z hz
    obtain ⟨i,hit,hzi⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hz,hzi⟩
  have hPieces (i : t) : (∫⁻ z in P i, f z) ≤ domainGradientEnergy Γ C gx gy := by
    have hbud := actual_domain_injective_piece_energy_le Γ C hInv hc hI hgeo u gx gy hw (P i)
      (hS.measurableSet.inter isOpen_ball.measurableSet) (inter_subset_left.trans hSC)
      (fun a ha b hb he => congrArg Subtype.val ((hi i).injective
        (a₁ := ⟨a,ha.2⟩) (a₂ := ⟨b,hb.2⟩) he))
    simpa only [actualWeakPieceEnergy, f, norm_normalizedWeakGradient_sq, planeCoordinates] using hbud
  calc
    _ ≤ ∫⁻ z in ⋃ i : t, P i, f z := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ ≤ ∑' i : t, ∫⁻ z in P i, f z := lintegral_iUnion_le P f
    _ ≤ ∑' _ : t, domainGradientEnergy Γ C gx gy := ENNReal.tsum_le_tsum hPieces
    _ = _ := by rw [tsum_fintype]; simp

end WP.V5.Spectral.OriginalNeumannForm
