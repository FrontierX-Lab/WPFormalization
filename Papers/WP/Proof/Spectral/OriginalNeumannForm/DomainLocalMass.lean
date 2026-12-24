import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualPlaneMassLocalConvergence
import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.DomainRepresentative

/-! Strong mass convergence on the actual domain quotient has the exact
local Euclidean meaning for its original upper-plane representative. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem measurable_domainProjection (hc : IsClosed C) :
    Measurable (projection Γ C (basePoint C hI)) := by
  classical
  exact (continuous_restrictedProjection Γ C).measurable.dite measurable_const hc.measurableSet

set_option maxHeartbeats 700000 in
private theorem map_domainProjection_compact_le (hInv : Invariant Γ C) (hc : IsClosed C)
    {S : Set ℍ} (hS : IsCompact S) (hSI : S ⊆ interior C) :
    ∃ N : ℕ, Measure.map (projection Γ C (basePoint C hI)) (volume.restrict S) ≤
      (N : ℝ≥0∞) • canonicalArea Γ C := by
  classical
  let π := projection Γ C (basePoint C hI)
  have hπ : Measurable π := measurable_domainProjection Γ C hI hc
  choose r hr _ _ hArea using fun z : interior C => local_area Γ C hInv hc (basePoint C hI) z z.2
  let U (z : interior C) := ball (z : ℍ) (r z)
  have hcover : S ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr
    ⟨⟨z,hSI hz⟩,mem_ball_self (hr ⟨z,hSI hz⟩)⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  refine ⟨t.card, Measure.le_iff.mpr fun B hB => ?_⟩
  rw [Measure.map_apply hπ hB, Measure.restrict_apply (hπ hB), Measure.smul_apply, smul_eq_mul]
  let P (i : t) := (π ⁻¹' B ∩ S) ∩ U i
  have hsub : π ⁻¹' B ∩ S ⊆ ⋃ i : t, P i := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := mem_iUnion₂.mp (ht hz.2)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hz,hxz⟩
  have hP (i : t) : volume (P i) ≤ canonicalArea Γ C B := by
    rw [← hArea i (P i) inter_subset_right (((hπ hB).inter hS.measurableSet).inter isOpen_ball.measurableSet)]
    exact measure_mono (fun q hq => by
      obtain ⟨z,hz,rfl⟩ := hq
      exact hz.1.1)
  calc
    _ ≤ volume (⋃ i : t, P i) := measure_mono hsub
    _ ≤ ∑' i : t, volume (P i) := measure_iUnion_le _
    _ ≤ ∑' _ : t, canonicalArea Γ C B := ENNReal.tsum_le_tsum hP
    _ = _ := by rw [tsum_fintype]; simp

/-- Totalized domain projection in the very same original real coordinates. -/
def domainPlaneProjection (p : Plane) : Space Γ C := projection Γ C (basePoint C hI) (pointAtPlane p)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem measurable_domainPlaneProjection (hc : IsClosed C) : Measurable (domainPlaneProjection Γ C hI) :=
  (measurable_domainProjection Γ C hI hc).comp measurable_pointAtPlane

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem domainPlaneLift_eq_projection (u : Space Γ C → ℂ) {p : Plane} (hp : p ∈ upperPlane) :
    domainPlaneLift Γ C hI u p = u (domainPlaneProjection Γ C hI p) := by
  rw [← pointAtPlane_of_upper hp]
  change domainPlaneLift Γ C hI u (planeCoordinates (pointAtPlane p)) =
    u (projection Γ C (basePoint C hI) (pointAtPlane (planeCoordinates (pointAtPlane p))))
  rw [pointAtPlane_coordinates]
  exact domainPlaneLift_coords Γ C hI u (pointAtPlane p)

set_option maxHeartbeats 1000000 in
/-- The compact real-coordinate mass measure pushes forward to a bounded
multiple of the actual canonical domain measure. -/
theorem map_domainPlaneProjection_compact_le (hInv : Invariant Γ C) (hc : IsClosed C)
    {K : Set Plane} (hK : IsCompact K) (hKI : K ⊆ planeInterior C) :
    ∃ A : ℝ≥0, Measure.map (domainPlaneProjection Γ C hI) (volume.restrict K) ≤
      (A : ℝ≥0∞) • canonicalArea Γ C := by
  let S := planeCoordinates ⁻¹' K
  let π := projection Γ C (basePoint C hI)
  have hπ := measurable_domainProjection Γ C hI hc
  let P := domainPlaneProjection Γ C hI
  have hP := measurable_domainPlaneProjection Γ C hI hc
  have hKU : K ⊆ upperPlane := fun p hp => (hKI hp).choose
  have hS := isCompact_preimage_planeCoordinates hK hKU
  have hSI : S ⊆ interior C := by
    intro z hz
    obtain ⟨_,h⟩ := hKI hz
    exact h
  obtain ⟨N,hN⟩ := map_domainProjection_compact_le Γ C hI hInv hc hS hSI
  obtain ⟨M,hM⟩ := (hS.image (UpperHalfPlane.continuous_im.pow 2)).bddAbove
  let A := Real.toNNReal M
  refine ⟨A * N, Measure.le_iff.mpr fun B hB => ?_⟩
  let b := B.indicator (1 : Space Γ C → ℝ≥0∞)
  have hb : Measurable b := measurable_const.indicator hB
  have hEq : (∫⁻ p in K, b (P p)) = Measure.map P (volume.restrict K) B := by
    rw [← lintegral_map hb hP, lintegral_indicator_one hB]
  have hEq' : (∫⁻ z in S, b (π z)) = Measure.map π (volume.restrict S) B := by
    rw [← lintegral_map hb hπ, lintegral_indicator_one hB]
  have hDensity : ∀ᵐ z ∂volume.restrict S, heightSquared z ≤ (A : ℝ≥0∞) :=
    (ae_restrict_mem hS.measurableSet).mono fun z hz =>
      ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem (fun w : ℍ => w.im ^ 2) hz))
  rw [← hEq, ENNReal.coe_mul, ENNReal.coe_natCast, Measure.smul_apply, smul_eq_mul, mul_assoc]
  calc
    _ = ∫⁻ z in S, heightSquared z * b (π z) := by
      rw [lintegral_planeCoordinates K hK.measurableSet (fun p => b (P p))
        (show Measurable (fun p => b (P p)) from hb.comp hP) hKU]
      unfold P domainPlaneProjection
      simp only [pointAtPlane_coordinates]
      rfl
    _ ≤ ∫⁻ z in S, (A : ℝ≥0∞) * b (π z) := lintegral_mono_ae
      (hDensity.mono fun z hz => by gcongr)
    _ = (A : ℝ≥0∞) * Measure.map π (volume.restrict S) B := by
      rw [lintegral_const_mul _ (show Measurable (fun z => b (π z)) from hb.comp hπ), hEq']
    _ ≤ _ := by
      have hB' := Measure.le_iff.mp hN B hB
      rw [Measure.smul_apply, smul_eq_mul] at hB'
      gcongr

/-- Strong actual domain `L²` convergence preserves the original weak lift
on every compact subset inside the domain interior. -/
theorem localL2Tendsto_domainPlaneLift (hInv : Invariant Γ C) (hc : IsClosed C)
    (F : ℕ → Space Γ C → ℂ) (f : Space Γ C → ℂ)
    (hF : ∀ n, MemLp (F n) 2 (canonicalArea Γ C)) (hf : MemLp f 2 (canonicalArea Γ C))
    (hT : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f))) :
    LocalL2Tendsto (planeInterior C) (fun n => domainPlaneLift Γ C hI (F n)) (domainPlaneLift Γ C hI f) := by
  intro K hK hKI
  obtain ⟨A,hA⟩ := map_domainPlaneProjection_compact_le Γ C hI hInv hc hK hKI
  obtain ⟨hP,hP',hTP⟩ := boundedPullback_tendstoLp (domainPlaneProjection Γ C hI)
    (measurable_domainPlaneProjection Γ C hI hc) A hA F f hF hf hT
  have hEq (u : Space Γ C → ℂ) :
      u ∘ domainPlaneProjection Γ C hI =ᵐ[volume.restrict K] domainPlaneLift Γ C hI u :=
    (ae_restrict_mem hK.measurableSet).mono fun p hp =>
      (domainPlaneLift_eq_projection Γ C hI u (hKI hp).choose).symm
  let hF' (n : ℕ) := (hP n).ae_eq (hEq (F n))
  let hf' := hP'.ae_eq (hEq f)
  have hfE : hP'.toLp (f ∘ domainPlaneProjection Γ C hI) = hf'.toLp (domainPlaneLift Γ C hI f) :=
    MemLp.toLp_congr hP' hf' (hEq f)
  have hFE (n : ℕ) : (hP n).toLp (F n ∘ domainPlaneProjection Γ C hI) =
      (hF' n).toLp (domainPlaneLift Γ C hI (F n)) := MemLp.toLp_congr (hP n) (hF' n) (hEq (F n))
  refine ⟨hF', hf', ?_⟩
  rw [← hfE]
  exact hTP.congr hFE

end WP.V5.Spectral.OriginalNeumannForm
