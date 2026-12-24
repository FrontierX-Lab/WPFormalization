import Papers.WP.Proof.Spectral.Classical.ActualAnnularExteriorQuarter
import Papers.WP.Proof.Spectral.Classical.ActualExteriorCutoffEnergy
import Papers.WP.Proof.Spectral.Classical.ActualBottomEigenvalue

/-! A compact complement of actual annuli suffices for the original
subquarter eigenvalue theorem, without a convex-core classification. -/

noncomputable section
set_option autoImplicit false

open Set Function MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.OperatorFormCore WP.V5.Stage1.CriticalTrials
open WP.Geometry.HyperbolicModel WP.ComplexPhaseHomotopy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem graph_compact_defect_of_annular_exterior
    {I : Type*} [Fintype I] (U : I → Set (OrbitSurface Γ))
    (hOpen : ∀ i, IsOpen (U i)) (hDisj : Pairwise (Disjoint on U))
    (hAnn : ∀ i, Nonempty (PuncturedComplex ≃ₜ U i)) (hCompact : IsCompact (⋃ i, U i)ᶜ)
    (q : ℝ) (hq : 0 < q) (hquarter : q < 1 / 4) :
    ∃ K : Set (OrbitSurface Γ), IsCompact K ∧ ∃ B : ℝ,
      ∀ p ∈ closedDifferentialGraph Γ,
        q * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re + B * ‖quotientL2Restrict Γ K p.1‖ ^ 2 := by
  let δ := (1 / 4 : ℝ) / q - 1
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hq).mpr (by linarith))
  have hδq : (1 + δ) * q = (1 / 4 : ℝ) := by
    dsimp only [δ]
    field_simp [hq.ne'] <;> ring
  have hOne : 0 < 1 + δ := by linarith
  obtain ⟨K, hK, C, _, hCut⟩ := actual_exterior_cutoff_energy Γ (⋃ i, U i) hCompact δ hδ
  let B := (C + 1 / 4) / (1 + δ)
  refine ⟨K, hK, B, ?_⟩
  let D : Set (ActualOperator.H Γ × ActualOperator.H Γ) := {p |
    q * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re + B * ‖quotientL2Restrict Γ K p.1‖ ^ 2}
  have hD : IsClosed D := by
    apply isClosed_le
    · fun_prop
    · exact ((Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).add
        (((quotientL2Restrict Γ K).continuous.comp continuous_fst).norm.pow 2 |>.const_mul B))
  have hCore : (compactCoreGraph Γ : Set (ActualOperator.H Γ × ActualOperator.H Γ)) ⊆ D := by
    intro p hp
    obtain ⟨u, v, hu, hv, huC, hUV, hup, hvp⟩ := (compactCoreGraph_mem_iff Γ p).mp hp
    obtain ⟨e, _, _, _, he, hePair⟩ := exists_compactCore_energy_density_eq_inner Γ p
      hu hv huC hUV hup hvp
    let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    have hE : complexSurfaceGradientDensity Γ u u₁ = e := by
      funext x
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
      rw [he z, complexSurfaceGradientDensity_projection]
    obtain ⟨w, hw, hwC, hwU, hMass, hEnergy⟩ := hCut u hu huC
    have hRay := actual_compact_annular_exterior_rayleigh_quarter Γ U hOpen hDisj hAnn w hw hwC hwU
    dsimp only at hEnergy hRay
    change (∫ x, complexSurfaceGradientDensity Γ w (hw.1.of_le (by simp)) x ∂OrbitSurface.area Γ) ≤
      (1 + δ) * (∫ x, complexSurfaceGradientDensity Γ u u₁ x ∂OrbitSurface.area Γ) +
        C * (∫ x in K, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) at hEnergy
    rw [hE, hePair] at hEnergy
    have hBound : (1 / 4 : ℝ) * (∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        (1 + δ) * (inner ℂ p.1 p.2).re + (C + 1 / 4) * (∫ x in K, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) := by
      linarith only [hMass, hEnergy, hRay]
    have hMul : (1 + δ) * (q * (∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ)) ≤
        (1 + δ) * ((inner ℂ p.1 p.2).re + B * (∫ x in K, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ)) := by
      rw [← mul_assoc, hδq, mul_add, ← mul_assoc]
      have hB : (1 + δ) * B = C + 1 / 4 := by
        dsimp [B]
        field_simp [hOne.ne']
      rwa [hB]
    have hNorm : ‖hu.2.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ := by
      rw [complexLp_norm_sq_eq_integral]
    have hRestrict : ‖quotientL2Restrict Γ K (hu.2.toLp u)‖ ^ 2 =
        ∫ x in K, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ := by
      rw [quotientL2Restrict_norm_sq]
      apply integral_congr_ae
      exact (ae_restrict_of_ae (MemLp.coeFn_toLp hu.2)).mono
        fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
    change q * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re + B * ‖quotientL2Restrict Γ K p.1‖ ^ 2
    rw [← hup, hNorm, hRestrict]
    rw [hup]
    exact le_of_mul_le_mul_left hMul hOne
  exact closure_minimal hCore hD

/-- The actual complete quotient has essential spectrum above the sharp
quarter threshold once its exterior is a finite collection of annuli. -/
theorem actual_essentialRealSpectrum_subset_quarter_of_annular_exterior
    {I : Type*} [Fintype I] (U : I → Set (OrbitSurface Γ))
    (hOpen : ∀ i, IsOpen (U i)) (hDisj : Pairwise (Disjoint on U))
    (hAnn : ∀ i, Nonempty (PuncturedComplex ≃ₜ U i)) (hCompact : IsCompact (⋃ i, U i)ᶜ)
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ)) :
    PartialSpectral.essentialRealSpectrum (laplacian Γ hG) ⊆ Ici (1 / 4 : ℝ) := by
  intro t ht
  by_contra hNot
  have hqtr : t < (1 / 4 : ℝ) := lt_of_not_ge hNot
  obtain ⟨q, hq, hq₁⟩ := exists_between (max_lt hqtr (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨K, hK, B, hDef⟩ :=
    graph_compact_defect_of_annular_exterior Γ U hOpen hDisj hAnn hCompact q
      ((le_max_right t 0).trans_lt hq) hq₁
  let A := laplacian Γ hG
  have hGraph : A.graph = closedDifferentialGraph Γ := laplacian_graph Γ hG
  have hEssential : PartialSpectral.essentialRealSpectrum A ⊆ Ici q := by
    refine essentialRealSpectrum_subset_of_compact_defect A (laplacian_selfAdjoint Γ hG)
      (laplacian_isClosed Γ hG) (quotientL2Restrict Γ K) q B ?_ ?_
    · intro p hp
      rw [hGraph] at hp
      exact hDef p hp
    · intro M hM
      rw [hGraph]
      exact totallyBounded_quotient_restricted_closedGraph Γ K hK M hM
  exact (not_le_of_gt ((le_max_left t 0).trans_lt hq)) (hEssential ht)

/-- On the original actual graph, a bottom strictly below one quarter on a
complete quotient with finitely many topological annuli is an actual eigenvalue. -/
theorem actual_bottom_isEigenvalue_of_annular_exterior
    {I : Type*} [Fintype I] (U : I → Set (OrbitSurface Γ))
    (hOpen : ∀ i, IsOpen (U i)) (hDisj : Pairwise (Disjoint on U))
    (hAnn : ∀ i, Nonempty (PuncturedComplex ≃ₜ U i)) (hCompact : IsCompact (⋃ i, U i)ᶜ)
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (hBottom : sInf (PartialSpectral.realSpectrum (laplacian Γ hG)) < 1 / 4) :
    PartialSpectral.IsEigenvalue (laplacian Γ hG)
      (sInf (PartialSpectral.realSpectrum (laplacian Γ hG))) := by
  let lam := sInf (PartialSpectral.realSpectrum (laplacian Γ hG))
  obtain ⟨q, hq, hq₁⟩ := exists_between (show max lam 0 < (1 / 4 : ℝ) from max_lt hBottom (by norm_num))
  obtain ⟨K, hK, B, hDef⟩ :=
    graph_compact_defect_of_annular_exterior Γ U hOpen hDisj hAnn hCompact q
      ((le_max_right lam 0).trans_lt hq) hq₁
  exact actual_bottom_isEigenvalue_of_compact_defect Γ hG K hK hDef ((le_max_left lam 0).trans_lt hq)

end WP.V5.Spectral.Classical
