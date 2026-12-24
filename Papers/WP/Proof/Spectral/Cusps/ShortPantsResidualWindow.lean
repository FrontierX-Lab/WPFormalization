import Papers.WP.Proof.Spectral.Cusps.ResidualPantsCount
import Papers.WP.Proof.Spectral.CriticalMatching.Projection.ProjectionResidual

/-! The finite-dimensional window uses residual eigenspace multiplicity,
so a mixed cusp/residual eigenvalue contributes only its residual part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (D : Cusps.CuspAtlas Γ) (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
local notation "H" => ActualPDE.L2Space Γ
local notation "A" => ActualOperator.laplacian Γ hG

/-- The actual orthogonal residual modes in the positive window. -/
def residualWindow (t : ℝ) : Submodule ℂ H :=
  ⨆ e : {e : ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ t},
    Cusps.residualEigenspace D hG e.val.val

private theorem residual_eigenspace_le (e : ActualOperator.LowEnergy) :
    Cusps.residualEigenspace D hG e.val ≤ eigenspace A e.val := by
  rw [Cusps.residualEigenspace,ite_eq_left (show 0 ≤ e.val ∧ e.val < 1/4 from e.property)]
  exact inf_le_left

private theorem residual_eigenspace_perp_cuspidal (e : ActualOperator.LowEnergy) :
    Cusps.residualEigenspace D hG e.val ≤ (Cusps.cuspidalSubspace D)ᗮ := by
  rw [Cusps.residualEigenspace,ite_eq_left (show 0 ≤ e.val ∧ e.val < 1/4 from e.property)]
  exact inf_le_right

theorem residual_window_le_actual_window (t : ℝ) :
    residualWindow Γ D hG t ≤ actualWindowSpace Γ hG t := by
  refine iSup_le fun e => ?_
  exact (residual_eigenspace_le Γ D hG e.val).trans
    (eigenspace_le_actualWindowSpace Γ hG t e.val e.property.1 e.property.2)

theorem residual_window_le_perp_cusp (t : ℝ) :
    residualWindow Γ D hG t ≤ (Cusps.cuspidalSubspace D)ᗮ :=
  iSup_le (fun e => residual_eigenspace_perp_cuspidal Γ D hG e.val)

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

theorem residualWindow_finite (t : ℝ) : FiniteDimensional ℂ (residualWindow Γ D hG t) := by
  let := actualWindowSpace_finite Γ hG t
  exact Submodule.finiteDimensional_of_le (residual_window_le_actual_window Γ D hG t)

/-- Project to the complete positive window. Orthogonality to its actual
residual modes forces the projection onto the cuspidal sector. -/
theorem actual_window_projection_cuspidal_of_perp_residual
    (hSplit : ∀ lam ∈ Ioo (0 : ℝ) (1 / 4),
      eigenspace A lam = Cusps.cuspidalEigenspace D hG lam ⊔ Cusps.residualEigenspace D hG lam)
    (t : ℝ) (f : H) (hf : f ∈ (residualWindow Γ D hG t)ᗮ) :
    let := actualWindowSpace_finite Γ hG t
    actualWindowProjection Γ hG t f ∈ Cusps.cuspidalSubspace D := by
  let := actualWindowSpace_finite Γ hG t
  let C := Cusps.cuspidalSubspace D
  let R := residualWindow Γ D hG t
  let W := actualWindowSpace Γ hG t
  let u := actualWindowProjection Γ hG t f
  have hW : W ≤ C ⊔ R := by
    refine iSup_le fun e => ?_
    rw [hSplit _ ⟨e.property.1, e.val.property.2⟩]
    exact sup_le_sup inf_le_right (le_iSup
      (fun e : {e : ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ t} =>
        Cusps.residualEigenspace D hG e.val.val) e)
  have hu : u ∈ Rᗮ := by
    have hp : f - u ∈ Rᗮ :=
      Submodule.orthogonal_le (residual_window_le_actual_window Γ D hG t)
        (projection_complement_mem Γ hG t f)
    simpa only [sub_sub_cancel] using Rᗮ.sub_mem hf hp
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp (hW (projection_mem_window Γ hG t f))
  have hxPerp : x ∈ Rᗮ := by
    intro r hr
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal C r).mp
      (residual_window_le_perp_cusp Γ D hG t hr) x hx)
  have hy0 : y = 0 := by
    have hi : y ∈ Rᗮ := by
      have h := Rᗮ.sub_mem hu hxPerp
      change actualWindowProjection Γ hG t f - x ∈ Rᗮ at h
      rw [← hxy,add_sub_cancel_left] at h
      exact h
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal R y).mp hi y hy)
  rw [hy0,add_zero] at hxy
  simpa only [← hxy] using hx

/-- Dimension is identified with the literal residual window measure,
including all actual residual eigenspace dimensions. -/
theorem residual_window_finrank_eq_count (t : ℝ) :
    (Module.finrank ℂ (residualWindow Γ D hG t) : ℝ≥0∞) =
      Cusps.residualLowMeasure D hG {e | e.val ≤ t} := by
  classical
  let sf := actualWindowEnergies_finite Γ hG t
  let s := sf.toFinset
  let R (e : ActualOperator.LowEnergy) := Cusps.residualEigenspace D hG e.val
  have hs : ∀ e, e ∈ s ↔ e ∈ actualWindowEnergies Γ hG t := fun e => sf.mem_toFinset
  have hR : residualWindow Γ D hG t = s.sup R := by
    apply le_antisymm
    · refine iSup_le fun e => ?_
      by_cases he : IsEigenvalue A e.val.val
      · exact Finset.le_sup (f := R) ((hs e.val).mpr ⟨e.property.1,e.property.2,he⟩)
      · exact ((residual_eigenspace_le Γ D hG e.val).trans
          (show eigenspace A e.val.val ≤ ⊥ from (not_ne_iff.mp he).le)).trans bot_le
    · refine Finset.sup_le fun e he => ?_
      obtain ⟨hp,ht,_⟩ := (hs e).mp he
      exact le_iSup (fun d : {e : ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ t} =>
        R d.val) ⟨e,hp,ht⟩
  let (e : ActualOperator.LowEnergy) : FiniteDimensional ℂ (R e) :=
    let := ActualOperator.finite_area_eigenspaces Γ hG e.val
    Submodule.finiteDimensional_of_le (residual_eigenspace_le Γ D hG e)
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hform := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hself] at hform
  have ho : Pairwise fun e d => Submodule.IsOrtho (R e) (R d) := by
    intro e d hed
    exact (partial_eigenspaces_orthogonal A hform e.val d.val
      (fun h => hed (Subtype.ext h))).mono
      (residual_eigenspace_le Γ D hG e) (residual_eigenspace_le Γ D hG d)
  rw [hR,finrank_finset_sup_of_pairwise_orthogonal s R ho,Nat.cast_sum]
  have hB : MeasurableSet {e : ActualOperator.LowEnergy | e.val ≤ t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  rw [Cusps.residualLowMeasure,Measure.sum_apply _ hB]
  symm
  refine (tsum_eq_sum (s := s) fun e he => ?_).trans ?_
  · by_cases hp : 0 < e.val
    · by_cases ht : e.val ≤ t
      · have hn : ¬ IsEigenvalue A e.val := fun hi => he ((hs e).mpr ⟨hp,ht,hi⟩)
        have hb : R e = ⊥ := le_antisymm ((residual_eigenspace_le Γ D hG e).trans
          (show eigenspace A e.val ≤ ⊥ from (not_ne_iff.mp hn).le)) bot_le
        have hzero : extendedDimension (Cusps.residualEigenspace D hG e.val) = 0 := by
          rw [show Cusps.residualEigenspace D hG e.val = ⊥ from hb,
            extendedDimension_eq_finrank, finrank_bot]
          norm_num
        simp [hp,hzero]
      · simp [hp,ht,Measure.smul_apply]
    · simp [hp]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hp,ht,_⟩ := (hs e).mp he
    simp [hp,ht,Measure.smul_apply,extendedDimension_eq_finrank,R]

end WP.V5.Spectral.ShortPantsResidual
