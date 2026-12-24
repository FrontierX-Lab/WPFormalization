import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.HalfPlaneReducedResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalPantsSpectralPolynomial
import Papers.WP.Proof.Spectral.Classical.ActualAnnularExteriorBottom
import Papers.WP.Proof.Spectral.Classical.PantsTopologicalEnds
import Papers.WP.Proof.Spectral.ActualCuspSpectrumExclusion
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialResolvent

/-! Sharp essential spectrum and the reduced resolvent of the original
Hecke quotient, including the limiting three-cusp operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.Classical WP.V5.Spectral.ModelZeta WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- The original closed normal-source operators all have essential spectrum
starting at or above one quarter. -/
theorem actual_normal_essentialRealSpectrum_subset_quarter (F : NormalSourceFamily) (s : ℝ≥0) :
    let _ := F.discrete s
    let _ := F.free s
    essentialRealSpectrum (laplacian (sourceGroup s) (F.graph s)) ⊆ Ici (1 / 4 : ℝ) := by
  dsimp only
  let : DiscreteTopology (sourceGroup s) := F.discrete s
  let : IsCancelSMul (sourceGroup s) ℍ := F.free s
  by_cases hs : s = 0
  · subst s
    let : MeasureTheory.IsFiniteMeasure (ActualPDE.surfaceArea (sourceGroup 0)) :=
      ⟨zero_waist_source_area_ne_top.lt_top⟩
    exact actual_essentialRealSpectrum_subset_quarter_ray (sourceGroup 0) (F.graph 0)
  · have hp : 0 < (s : ℝ) :=
      lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
    let u : Waist := ⟨s.val,hp⟩
    let R := sourceParabolicAtWaist (s : ℝ) hp
    let l := literalWaistLift u
    obtain ⟨pants⟩ := literal_positive_pants_topology u
    let e := (Joint.liftHomeomorph R l).trans pants
    obtain ⟨U, hOpen, hDisj, hCompact, hAnn⟩ := pantsInterior_three_annular_ends
    let V (i : Fin 3) := e ⁻¹' U i
    have hV (i : Fin 3) : IsOpen (V i) := (hOpen i).preimage e.continuous
    have hVD : Pairwise (Disjoint on V) := by
      intro i j hne
      change Disjoint (V i) (V j)
      rw [Set.disjoint_left]
      intro p hi hj
      exact Set.disjoint_left.mp (hDisj hne) hi hj
    have hVK : IsCompact (⋃ i, V i)ᶜ := by
      change IsCompact (⋃ i, e ⁻¹' U i)ᶜ
      rw [← preimage_iUnion, ← preimage_compl]
      exact e.isClosedEmbedding.isCompact_preimage hCompact
    have hVA (i : Fin 3) : Nonempty (WP.ComplexPhaseHomotopy.PuncturedComplex ≃ₜ V i) := by
      obtain ⟨ann⟩ := hAnn i
      let e₀ : V i ≃ₜ U i := e.subtype (fun _ => Iff.rfl)
      exact ⟨ann.trans e₀.symm⟩
    exact actual_essentialRealSpectrum_subset_quarter_of_annular_exterior
      (sourceGroup s) V hV hVD hVA hVK (F.graph s)

/-- On each original quotient the actual orthogonal low-mode projection
leaves an operator-norm analytic reduced resolvent on `Re z > 1/2`. -/
theorem exists_actual_normal_rightHalfPlane_reduced_resolvent (F : NormalSourceFamily)
    (s : ℝ≥0) :
    let _ := F.discrete s
    let _ := F.free s
    let A := laplacian (sourceGroup s) (F.graph s)
    let v := modelEnergy s.val
    ∃ (P : ActualOperator.H (sourceGroup s) →L[ℂ] ActualOperator.H (sourceGroup s))
      (Q : ℂ → ActualOperator.H (sourceGroup s) →L[ℂ] ActualOperator.H (sourceGroup s)),
      IsSelfAdjoint P ∧ (∀ x, P x ∈ eigenspace A v) ∧
      (∀ x ∈ eigenspace A v, P x = x) ∧
      AnalyticOnNhd ℂ Q (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z * (1 - z) ≠ (v : ℂ) →
        Q z = (partialResolvent A (z * (1 - z))).comp (1 - P) ∧
        partialResolvent A (z * (1 - z)) =
          ((v : ℂ) - z * (1 - z))⁻¹ • P + Q z := by
  dsimp only
  let Γ := sourceGroup s
  let : DiscreteTopology Γ := F.discrete s
  let : IsCancelSMul Γ ℍ := F.free s
  let hG := F.graph s
  let v := modelEnergy s.val
  have hv : 0 ≤ v := by
    rcases lt_or_eq_of_le s.property with hp | hs
    · exact (modelEnergy_positive s.val hp).le
    · change 0 ≤ modelEnergy s.val
      rw [← hs, modelEnergy_at_zero]
  exact exists_rightHalfPlane_reduced_resolvent (laplacian Γ hG)
    (laplacian_selfAdjoint Γ hG) (laplacian_isClosed Γ hG) (laplacian_nonnegative Γ hG)
    (actual_laplacian_has_nonreal_resolvent Γ hG) v hv (modelEnergy_below_quarter _)
    (actual_normal_essentialRealSpectrum_subset_quarter F s)
    (fun t ht hEig => ((actual_normal_small_spectral_data F s).1 t ht).mp hEig)

end WP.V5.Spectral.SchulzeExact
