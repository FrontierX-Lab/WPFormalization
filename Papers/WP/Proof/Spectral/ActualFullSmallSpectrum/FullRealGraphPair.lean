import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.FullRealDimension
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.SmoothEigenspan
import Papers.WP.Proof.Spectral.OperatorFormCore.RealEigenspan

/-! Every vector of the original real pointwise span has its original smooth
graph pair and every nonzero vector has the strict quarter-energy bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open ActualOperator WP.V5.Spectral.OperatorFormCore
open WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.WeakRealForm WP.V5.Spectral.ActualSmoothL2

variable (K : Subgroup SL(2, ℝ)) [DiscreteTopology K] [IsCancelSMul K ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph K))
  [IsFiniteMeasure (ActualPDE.surfaceArea K)]

/-- The real pointwise vector is the literal real value of a smooth member
of the complete original small spectral span. -/
theorem actual_fullSmallReal_graph_pair (r : fullSmallRealSpace K hG) :
    let u (p : ActualPDE.Surface K) := ((r.val p : ℝ) : ℂ)
    ∃ g : ActualPDE.Surface K → ℂ,
      ∃ hu : ActualPDE.IsSmoothSquareIntegrable K u, ∃ hg : MemLp g 2 (ActualPDE.surfaceArea K),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression K u z = g (OrbitSurface.projection K z)) ∧
        (r ≠ 0 → (inner ℂ (hu.2.toLp u) (hg.toLp g)).re < (1 / 4 : ℝ) * ‖hu.2.toLp u‖ ^ 2) := by
  intro u
  let A := laplacian K hG
  let S : Set ℝ := Ico 0 (1 / 4)
  have huMem : u ∈ rawWindow K hG (1 / 4) :=
    real_cast_mem _ (rawWindow_conjugate K hG (1 / 4)) r
  let w : rawWindow K hG (1 / 4) := ⟨u,huMem⟩
  have hu := rawWindow_smooth K hG (1 / 4) w
  have huL : hu.2.toLp u ∈ (realEigenspan A S).map A.domain.subtype := by
    rw [fullSmallEigenspan_map_eq_windowPlusConstant K hG]
    exact (rawToWindow K hG (1 / 4) w).property
  obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.mp huL
  let v : realEigenspan A S := ⟨p,hp⟩
  obtain ⟨g,hv,hg,hL,hGraph,hDiff⟩ := actualEigenspanRepresentative_spec K hG S v
  have hEq : actualEigenspanRepresentative K hG S v = u :=
    original_smooth_eq_of_ae K _ _ hv hu ((MemLp.toLp_eq_toLp_iff hv.2 hu.2).mp (hL.trans hpe))
  refine ⟨g,hu,hg,?_,?_⟩
  · simpa only [hEq] using hDiff
  · intro hr
    have hNon : (v.val : ActualOperator.H K) ≠ 0 := by
      intro he
      have heL : rawToWindow K hG (1 / 4) w = 0 := by
        apply Subtype.ext
        exact hpe.symm.trans he
      have hw : w = 0 := (rawToWindow_bijective K hG (1 / 4)).injective (by simpa using heL)
      apply hr
      apply Subtype.ext
      funext q
      have hq := congrFun (congrArg Subtype.val hw) q
      exact Complex.ofReal_eq_zero.mp hq
    rw [← hpe, hGraph]
    exact realEigenspan_energy_lt A (laplacian_selfAdjoint K hG) S (1 / 4)
      (fun _ hz => hz.2) v.property (fun he => hNon (congrArg Subtype.val he))

end WP.V5.Spectral.Classical
