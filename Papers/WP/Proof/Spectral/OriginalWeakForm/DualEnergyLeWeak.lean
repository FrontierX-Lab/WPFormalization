import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualWeakCompactGreen
import Papers.WP.Proof.Spectral.OriginalWeakForm.BoundDualEnergyOnCore

/-! Once the actual mixed weak compact Green identity is in place, each
score in the original dual energy is bounded by the original weak energy. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.CriticalTrials
open WP.V5.DenseSpectral.ActualDualEnergy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

private theorem locallyIntegrableOn_plane_aestronglyMeasurable {g : Plane → ℂ}
    (h : LocallyIntegrableOn g upperPlane volume) :
    AEStronglyMeasurable (g ∘ planeCoordinates) (volume : Measure ℍ) := by
  have hM := h.aestronglyMeasurable
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hA := upperHalfPlane_ae_of_plane_ae ((ae_restrict_iff' hO.measurableSet).mp hM.ae_eq_mk)
  have hm := hM.stronglyMeasurable_mk.measurable.comp measurableEmbedding_planeCoordinates.measurable
  exact hm.aestronglyMeasurable.congr (hA.mono fun z hz => (hz z.im_pos).symm)

private theorem normalizedWeakGradient_aestronglyMeasurable {gx gy : Plane → ℂ}
    (hx : LocallyIntegrableOn gx upperPlane volume) (hy : LocallyIntegrableOn gy upperPlane volume) :
    AEStronglyMeasurable (normalizedWeakGradient gx gy) (volume : Measure ℍ) := by
  have hY := UpperHalfPlane.continuous_im.aestronglyMeasurable (μ := (volume : Measure ℍ))
  have hC : Continuous (fun p : ℂ × ℂ => pair p.1 p.2) := by
    apply (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  exact hC.comp_aestronglyMeasurable
    ((hY.smul (locallyIntegrableOn_plane_aestronglyMeasurable hx)).prodMk
      (hY.smul (locallyIntegrableOn_plane_aestronglyMeasurable hy)))

/-- A finite original weak energy is the squared norm of the physical
normalized gradient in the actual fundamental-domain `L²` space. -/
theorem normalizedWeakGradient_memLp {u : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ}
    (hW : IsWeakGradient Γ u gx gy) (hE : gradientEnergy Γ gx gy < ∞) :
    ∃ hM : MemLp (normalizedWeakGradient gx gy) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ)),
      gradientEnergy Γ gx gy = ENNReal.ofReal (‖hM.toLp (normalizedWeakGradient gx gy)‖ ^ 2) := by
  have ha := (normalizedWeakGradient_aestronglyMeasurable hW.2.1 hW.2.2.1).restrict
    (s := OrbitSurface.fundamentalDomain Γ)
  let g := normalizedWeakGradient gx gy
  have hInt : (∫⁻ z in OrbitSurface.fundamentalDomain Γ, ENNReal.ofReal (‖g z‖ ^ 2)) =
      gradientEnergy Γ gx gy := by
    unfold gradientEnergy g
    simp_rw [norm_normalizedWeakGradient_sq, planeCoordinates]
  have hM : MemLp g 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ)) := by
    apply (memLp_two_iff_integrable_sq_norm ha).mpr
    refine ⟨ha.norm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (‖g z‖))).mpr ?_⟩
    rwa [hInt]
  exact ⟨hM,hInt.symm.trans (lintegral_norm_sq_eq hM)⟩

private theorem physical_inner_toLp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ z, inner ℂ (f z) (g z) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hz'
  rw [hz,hz']

private theorem quotient_inner_toLp (u w : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) (hw : MemLp w 2 (ActualPDE.surfaceArea Γ)) :
    inner ℂ (hu.toLp u) (hw.toLp w) = ∫ z, conj (u z) * w z ∂ActualPDE.surfaceArea Γ := by
  rw [physical_inner_toLp hu hw]
  simp only [RCLike.inner_apply, mul_comm]

set_option maxHeartbeats 1600000 in
/-- The reverse inequality uses the exact original weak derivatives and the
original compact graph, including when the surface has infinite area. -/
theorem dualEnergy_le_weakEnergy (u : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) : energy Γ hG (hu.toLp u) ≤ weakEnergy Γ u := by
  refine le_iInf fun gx => le_iInf fun gy => le_iInf fun hW => ?_
  by_cases h : gradientEnergy Γ gx gy = ∞
  · rw [h]; exact le_top
  obtain ⟨hM,hEq⟩ := normalizedWeakGradient_memLp Γ hW (lt_top_iff_ne_top.mpr h)
  let A := hM.toLp (normalizedWeakGradient gx gy)
  apply actualDualEnergy_le_of_compactCore_score_le Γ hG
  intro p
  obtain ⟨v,w,hv,hw,hvC,hD,hP,hQ⟩ := (compactCoreGraph_mem_iff Γ p.val).mp p.property
  obtain ⟨hV,hEnergy⟩ := normalizedLiftGradient_core_energy Γ hG p hv hw hvC hD hP hQ
  let B := hV.toLp (normalizedLiftGradient Γ v)
  have hAB : inner ℂ (hu.toLp u) p.val.2 = inner ℂ A B := by
    rw [← hQ, quotient_inner_toLp Γ u w hu hw, quotient_weak_compact_green Γ u v w hu hv hvC hw hD gx gy hW,
      physical_inner_toLp hM hV]
  have hSub : compactCoreGraph Γ ≤ (laplacian Γ hG).graph := by
    rw [laplacian_graph]
    exact (compactCoreGraph Γ).le_topologicalClosure
  obtain ⟨d, hd, hd'⟩ := (laplacian Γ hG).mem_graph_iff.mp (hSub p.property)
  have hBB : ‖B‖ ^ 2 = (inner ℂ p.val.1 p.val.2).re := by
    change ‖hV.toLp (normalizedLiftGradient Γ v)‖ ^ 2 = _
    rw [hEnergy, ← hd, ← hd', WP.V5.Spectral.OriginalRayleigh.source_energy_eq_domain_inner Γ hG d,
      ENNReal.toReal_ofReal (laplacian_nonnegative Γ hG d)]
  change ENNReal.ofReal (2 * (inner ℂ (hu.toLp u) p.val.2).re -
      (inner ℂ p.val.1 p.val.2).re) ≤ _
  rw [hEq, hAB, ← hBB]
  apply ENNReal.ofReal_le_ofReal
  change 2 * (inner ℂ A B).re - ‖B‖ ^ 2 ≤ ‖A‖ ^ 2
  have hAB₂ : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * (inner ℂ A B).re + ‖B‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) A B
  linarith only [hAB₂, sq_nonneg ‖A - B‖]

end WP.V5.Spectral.OriginalWeakForm
