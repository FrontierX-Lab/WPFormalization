import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Task2.CriticalMoving.Cusps
open WP.Geometry.HyperbolicModel ConvexDomain Axial

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : CuspAtlas Gamma)

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] in
/-- The actual period-one generator is nonidentity, for EITHER SL sign. -/
theorem atlas_generator_ne_one (j : Fin C.count) : C.generator j ≠ 1 := by
  intro hzero
  have h := congrArg (fun A : SL(2, ℝ) => (C.scaling j)⁻¹ * A * C.scaling j)
    (C.conjugacy j)
  rw [hzero] at h
  have hn : (if C.positiveSign j then parabolicA 1 else minusIdentity * parabolicA 1) = 1 := by
    simpa only [Subgroup.coe_one, mul_one, inv_mul_cancel, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel_left] using h.symm
  split_ifs at hn
  · have he := congrArg (fun A : SL(2, ℝ) => A 0 1) hn
    norm_num [parabolicA] at he
  · have he := congrArg (fun A : SL(2, ℝ) => A 0 1) hn
    change (((!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 0, 1]) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 at he
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at he

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] in
/-- The original trace normalization is actual SL trace, with both signs kept. -/
theorem atlas_generator_abs_trace (j : Fin C.count) :
    |Matrix.trace (C.generator j : SL(2, ℝ)).val| = 2 := by
  rw [C.conjugacy j, trace_conjugate]
  split_ifs
  · norm_num [parabolicA, Matrix.trace_fin_two]
  · change |Matrix.trace ((!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 0, 1])| = 2
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- A genuine atlas index forces SAME ambient noncompactness by the compact
no-parabolic theorem, not by a noncompact-open-subset inference. -/
theorem actual_noncompact_of_atlas_index (j : Fin C.count) :
    ¬ IsCompact (univ : Set (ActualPDE.Surface Gamma)) := by
  intro hc
  have hQ : IsCompact (imageDomain Gamma univ) := by rwa [imageDomain_univ]
  have hh := nonidentity_abs_trace_gt_two Gamma univ UpperHalfPlane.I
    (univInvariant Gamma) univGeodesicallyConvex (mem_univ _) hQ (C.generator j)
    (atlas_generator_ne_one Gamma C j)
  rw [atlas_generator_abs_trace Gamma C j] at hh
  exact (lt_irrefl (2 : ℝ)) hh

theorem actual_noncompact_of_positive_cusp_atlas (hc : 0 < C.count) :
    ¬ IsCompact (univ : Set (ActualPDE.Surface Gamma)) :=
  actual_noncompact_of_atlas_index Gamma C ⟨0, hc⟩

end WP.V5.Task2.CriticalMoving.Cusps
