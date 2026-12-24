import Papers.WP.Proof.Spectral.OperatorFormCore.RealEigenspan
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy
import Math.Geometry.PoincareAreaBasic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth representatives and their linear dependence on an original
finite-eigenvector sum on the actual quotient. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.V5.Spectral.OperatorFormCore
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar WP.V5.Stage1.CriticalTrials
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))

local notation "A" => laplacian Γ hG

private def smoothGraphRepresentativeDomain : Submodule ℂ (A).domain where
  carrier := {p | ∃ f v : ActualPDE.Surface Γ → ℂ,
    ∃ hf : ActualPDE.IsSmoothSquareIntegrable Γ f, ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
    hf.2.toLp f = (p : H Γ) ∧ hv.toLp v = A p ∧
    ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ f z = v (OrbitSurface.projection Γ z)}
  zero_mem' := by
    refine ⟨0, 0, smoothSquareIntegrable_zero Γ, MemLp.zero, ?_, ?_,
      fun z => positiveHyperbolicExpression_zero Γ z⟩
    · exact MemLp.toLp_zero _
    · rw [show A (0 : (A).domain) = 0 from (A).toFun.map_zero]
      exact MemLp.toLp_zero _
  add_mem' := by
    intro p q hp hq
    obtain ⟨f,v,hf,hv,hfp,hvp,hΔp⟩ := hp
    obtain ⟨g,w,hg,hw,hgq,hwq,hΔq⟩ := hq
    refine ⟨f+g,v+w,smoothSquareIntegrable_add Γ f g hf hg,hv.add hw, ?_, ?_, fun z => ?_⟩
    · change (hf.2.add hg.2).toLp (f+g) = (p : H Γ) + (q : H Γ)
      rw [MemLp.toLp_add hf.2 hg.2, hfp, hgq]
    · rw [MemLp.toLp_add hv hw, hvp, hwq]
      exact ((A).toFun.map_add p q).symm
    · rw [positiveHyperbolicExpression_add Γ f g hf hg, hΔp z, hΔq z]
      rfl
  smul_mem' := by
    intro c p hp
    obtain ⟨f,v,hf,hv,hfp,hvp,hΔ⟩ := hp
    refine ⟨c • f, c • v, smoothSquareIntegrable_smul Γ c f hf, hv.const_smul c,
      ?_, ?_, fun z => ?_⟩
    · change (hf.2.const_smul c).toLp (c • f) = c • (p : H Γ)
      rw [MemLp.toLp_const_smul c hf.2, hfp]
    · rw [MemLp.toLp_const_smul c hv, hvp]
      exact ((A).toFun.map_smul c p).symm
    · rw [positiveHyperbolicExpression_smul Γ c f hf, hΔ z]
      rfl

/-- Every original finite sum of real modes has an actual smooth graph pair. -/
theorem exists_actual_smooth_eigenspan_representative
    (s : Set ℝ) (p : realEigenspan A s) :
    ∃ f v : ActualPDE.Surface Γ → ℂ,
      ∃ hf : ActualPDE.IsSmoothSquareIntegrable Γ f, ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
      hf.2.toLp f = ((p.val : (A).domain) : H Γ) ∧ hv.toLp v = A p.val ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ f z = v (OrbitSurface.projection Γ z) := by
  have hLe : realEigenspan A s ≤ smoothGraphRepresentativeDomain Γ hG := by
    apply iSup_le
    intro lam p hp
    have hP : A p = (lam.val : ℂ) • (p : H Γ) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hp)
    have hE : (p : H Γ) ∈ eigenspace A lam.val :=
      (mem_eigenspace_iff A lam.val _).mpr ⟨p.property, hP⟩
    rw [← SetLike.mem_coe, eigenspace_carrier_eq_pde Γ hG] at hE
    obtain ⟨f,hf,hp⟩ := hE
    let c : ℂ := lam.val
    have hV := hf.1.2.const_smul c
    refine ⟨f, c • f, hf.1, hV, hp, ?_, hf.2⟩
    rw [MemLp.toLp_const_smul c hf.1.2, hp]
    exact hP.symm
  exact hLe p.property

omit hG in
/-- Original area is positive on every nonempty open quotient set. -/
theorem actual_surfaceArea_isOpenPosMeasure : (ActualPDE.surfaceArea Γ).IsOpenPosMeasure := by
  refine ⟨fun O hO hne => ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.preimage (OrbitSurface.continuous_projection Γ)) x hp
  obtain ⟨ρ, hρ, hIsom⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  let t := min r ρ
  have ht : 0 < t := lt_min hr hρ
  have hsub : ball x t ⊆ ball x ρ := ball_subset_ball (min_le_right _ _)
  have hinj : InjOn (OrbitSurface.projection Γ) (ball x t) := by
    intro y hy z hz he
    exact congrArg Subtype.val (hIsom.injective (show
      OrbitSurface.projection Γ (⟨y, hsub hy⟩ : ball x ρ) =
        OrbitSurface.projection Γ (⟨z, hsub hz⟩ : ball x ρ) from he))
  have hB := (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top x t ht).1
  rw [← OrbitSurface.area_image Γ (s := ball x t) measurableSet_ball hinj] at hB
  exact (hB.trans_le (measure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact hball (ball_subset_ball (min_le_left _ _) hy)))).ne'

omit hG in
private theorem actual_smooth_representative_eq
    {f g : ActualPDE.Surface Γ → ℂ} (hFc : Continuous f) (hGc : Continuous g)
    (hF : MemLp f 2 (ActualPDE.surfaceArea Γ)) (hG : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (h : hF.toLp f = hG.toLp g) : f = g := by
  let : (ActualPDE.surfaceArea Γ).IsOpenPosMeasure := actual_surfaceArea_isOpenPosMeasure Γ
  apply Measure.eq_of_ae_eq (μ := ActualPDE.surfaceArea Γ) _ hFc hGc
  have hFr := hF.coeFn_toLp
  rw [h] at hFr
  exact hFr.symm.trans hG.coeFn_toLp

/-- The unique original smooth function underlying the actual low spectral span
depends linearly on its domain vector. -/
def actualEigenspanRepresentative (s : Set ℝ) :
    realEigenspan A s →ₗ[ℂ] (ActualPDE.Surface Γ → ℂ) := by
  let f (p : realEigenspan A s) := (exists_actual_smooth_eigenspan_representative Γ hG s p).choose
  have h (p : realEigenspan A s) : ∃ v : ActualPDE.Surface Γ → ℂ,
      ∃ hf : ActualPDE.IsSmoothSquareIntegrable Γ (f p), ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
      hf.2.toLp (f p) = (p.val : H Γ) ∧ hv.toLp v = A p.val ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (f p) z = v (OrbitSurface.projection Γ z) :=
    (exists_actual_smooth_eigenspan_representative Γ hG s p).choose_spec
  have hRep (p : realEigenspan A s) : ∃ hf : ActualPDE.IsSmoothSquareIntegrable Γ (f p),
      hf.2.toLp (f p) = (p.val : H Γ) := by
    obtain ⟨_, hf, _, hfp, _, _⟩ := h p
    exact ⟨hf, hfp⟩
  choose hh hEq using hRep
  have hc (p : realEigenspan A s) : Continuous (f p) :=
    actual_complex_surface_continuous Γ (f p) ((hh p).1.of_le (by simp))
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro p q
    apply actual_smooth_representative_eq Γ (hc (p+q)) ((hc p).add (hc q))
      (hh (p+q)).2 ((hh p).2.add (hh q).2)
    rw [hEq, MemLp.toLp_add (hh p).2 (hh q).2, hEq, hEq]
    rfl
  · intro c p
    apply actual_smooth_representative_eq Γ (hc (c • p)) ((hc p).const_smul c)
      (hh (c • p)).2 ((hh p).2.const_smul c)
    rw [hEq, MemLp.toLp_const_smul c (hh p).2, hEq]
    rfl

theorem actualEigenspanRepresentative_spec
    (s : Set ℝ) (p : realEigenspan A s) :
    ∃ v : ActualPDE.Surface Γ → ℂ,
      ∃ hf : ActualPDE.IsSmoothSquareIntegrable Γ (actualEigenspanRepresentative Γ hG s p),
      ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
      hf.2.toLp (actualEigenspanRepresentative Γ hG s p) = (p.val : H Γ) ∧
      hv.toLp v = A p.val ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (actualEigenspanRepresentative Γ hG s p) z =
        v (OrbitSurface.projection Γ z) :=
  (exists_actual_smooth_eigenspan_representative Γ hG s p).choose_spec

end WP.V5.Task2.CriticalMoving.ActualOperator
