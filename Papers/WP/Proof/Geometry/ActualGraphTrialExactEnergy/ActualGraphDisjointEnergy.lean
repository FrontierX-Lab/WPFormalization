import Papers.WP.Proof.Geometry.ActualGraphTrialExactEnergy.ActualGraphCellSeams
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialEnergyBudget

/-! Genuine half-open graph cells have their exact local energies and
pairwise-disjoint ACTUAL quotient images. The original injective saturated
FD formula therefore supplies the lower energy inequality. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualHalfOpenGraphEnergyCell (R : F → ℝ) (c : F) : Set ℍ :=
  (actualPrimitiveFermiChart Gamma c.val).symm ''
    (Ioo (-R c - 1) (R c + 1) ×ˢ Ico (0 : ℝ) 1)

theorem actual_halfopen_graph_cell_energy (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy) (c : F) :
    actualWeakPieceEnergy (actualHalfOpenGraphEnergyCell Gamma F R c) Gx Gy =
      ENNReal.ofReal (conductance (Classes.length Gamma c.val) (R c) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
  have he := actual_primitive_Fermi_angular_seam_ae Gamma c.val (Ioo (-R c - 1) (R c + 1))
  have hm : volume.restrict (actualHalfOpenGraphEnergyCell Gamma F R c) =
      volume.restrict (actualStarTrialEnergyCell Gamma F R c) := Measure.restrict_congr_set he
  unfold actualWeakPieceEnergy
  rw [hm]
  exact actualGlobalStarTrial_cell_energy Gamma F hs hd R hR hwidth a Gx Gy hw c

include hs hd in
theorem actual_halfopen_graph_cells_disjoint (R : F → ℝ)
    (hwidth : ∀ c, R c + 1 ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2))) :
    Pairwise fun c d : F => Disjoint
      (OrbitSurface.projection Gamma '' actualHalfOpenGraphEnergyCell Gamma F R c)
      (OrbitSurface.projection Gamma '' actualHalfOpenGraphEnergyCell Gamma F R d) := by
  have hsub (c : F) : OrbitSurface.projection Gamma '' actualHalfOpenGraphEnergyCell Gamma F R c ⊆
      classCollar Gamma c.val := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hr : |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)) :=
      (abs_lt.mpr ⟨by linarith [hp.1.1], hp.1.2⟩).trans_le (hwidth c)
    exact (actual_primitive_frame_distance_le Gamma c.val p).trans_lt hr
  intro c d hne
  exact (original_cut_classCollars_disjoint Gamma F hs hd hne).mono (hsub c) (hsub d)

theorem actualGlobalStarTrial_energy_reverse (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy) :
    (∑ c : F, ENNReal.ofReal (conductance (Classes.length Gamma c.val) (R c) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2)) ≤
      gradientEnergy Gamma Gx Gy := by
  classical
  let S := actualHalfOpenGraphEnergyCell Gamma F R
  let T (c : F) := OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S c)
  let rho := fun z : ℍ => ENNReal.ofReal
    (z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2))
  have hS (c : F) : MeasurableSet (S c) :=
    (actualPrimitiveFermiChart Gamma c.val).symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ioo.prod measurableSet_Ico)
  have hT (c : F) : MeasurableSet (T c) := actual_quotient_saturation_measurable Gamma (S c) (hS c)
  have hinj (c : F) : InjOn (OrbitSurface.projection Gamma) (S c) :=
    (actual_primitive_closed_cell_projection_inj Gamma c.val (hs c.val c.property)
      (-R c - 1) (R c + 1) (fun r hr =>
        (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩).trans_lt (hwidth c))).mono
          (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hdisj : Pairwise fun c d : F => Disjoint (T c) (T d) := by
    intro c d hne
    exact Set.disjoint_left.mpr fun z hz hz' =>
      Set.disjoint_left.mp (actual_halfopen_graph_cells_disjoint Gamma F hs hd R
        (fun c => (hwidth c).le) hne) hz hz'
  have hrho := actual_whole_weak_density_aemeasurable Gamma _ Gx Gy hw
  have hEq (c : F) : (∫⁻ z in S c, rho z) =
      ∫⁻ z in OrbitSurface.fundamentalDomain Gamma, (T c).indicator rho z :=
    actual_injective_lintegral_eq_saturated_FD Gamma (S c) (hS c) (hinj c) rho hrho
      (actual_whole_weak_density_deck_invariant Gamma _ Gx Gy hw)
  have hpoint (z : ℍ) : (∑ c : F, (T c).indicator rho z) ≤ rho z := by
    by_cases hm : ∃ c : F, z ∈ T c
    · obtain ⟨c, hc⟩ := hm
      rw [Finset.sum_eq_single c]
      · rw [indicator_of_mem hc]
      · intro d _ hne
        exact indicator_of_notMem (fun hd => Set.disjoint_left.mp (hdisj hne) hd hc) _
      · exact fun h => (h (Finset.mem_univ c)).elim
    · have hz (c : F) : (T c).indicator rho z = 0 := indicator_of_notMem (fun h => hm ⟨c, h⟩) _
      simp only [hz, Finset.sum_const_zero, zero_le]
  have hmono := lintegral_mono (μ := volume.restrict (OrbitSurface.fundamentalDomain Gamma)) hpoint
  rw [lintegral_finsetSum' _ (fun c _ => (hrho.indicator (hT c)).restrict)] at hmono
  calc
    _ = ∑ c : F, ∫⁻ z in S c, rho z := by
      apply Finset.sum_congr rfl
      intro c _
      exact (actual_halfopen_graph_cell_energy Gamma F hs hd R hR
        (fun c => (hwidth c).le) a Gx Gy hw c).symm
    _ = ∑ c : F, ∫⁻ z in OrbitSurface.fundamentalDomain Gamma, (T c).indicator rho z :=
      Finset.sum_congr rfl (fun c _ => hEq c)
    _ ≤ _ := hmono

end WP.V5.Stage1.FermiCollar
