import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCuspForceSmoothSupport
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightEisensteinForm
import Papers.WP.Proof.Spectral.Funnel.Energy.LocalHomogeneousCuspTail
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointEigenRepresentative

/-! The analytic graph remainder of an original Eisenstein column is an
actual smooth solution with exactly homogeneous high physical cusp tails. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ComplexConjugate Interval

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The compact forced original graph column is smooth in the actual
surface charts and homogeneous strictly above its own physical seam. -/
theorem original_forced_cusp_column_smooth_homogeneous
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (s : ℂ) (β : Fin C.count→ℂ)
    (j : Fin C.count) {T : ℝ} (hT : ∀ i,C.height i<T) (F : Fin C.count→ℂ→V)
    (hF : ∀ i z,(F i z:Q→ℂ)=ᵐ[μ] explicitActualCuspForce Γ C i z T)
    (v : V) (u : Q→ℂ) (hu : Continuous u) (huRep : u=ᵐ[μ] (v:Q→ℂ))
    (hGraph : (v,(s*(1-s)) • v-F j s-∑ i,β i • F i (1-s))∈(laplacian Γ hG).graph) :
    ActualPDE.IsSmoothSquareIntegrable Γ u ∧
      ∀ (i : Fin C.count) (x : ℝ) (y : {y : ℝ // 0<y}), T+1<y.val →
        let z := C.scaling i • Cusps.upperPoint x y
        ActualPDE.positiveHyperbolicExpression Γ u z=(s*(1-s))*u (OrbitSurface.projection Γ z) := by
  classical
  let f (i : Fin C.count) (z : ℂ) := explicitActualCuspForce Γ C i z T
  let w : Q→ℂ := ∑ i,β i • f i (1-s)
  let g : Q→ℂ := -f j s-w
  have hL (i : Fin C.count) (z : ℂ) : MemLp (f i z) 2 μ :=
    (memLp_congr_ae (hF i z)).mp (Lp.memLp (F i z))
  have hFvec (i : Fin C.count) (z : ℂ) : (hL i z).toLp (f i z)=F i z :=
    Lp.ext ((hL i z).coeFn_toLp.trans (hF i z).symm)
  obtain ⟨hW,hWvec⟩ := toLp_original_finite_mode_sum Γ C (fun i => f i (1-s))
    (fun i => hL i (1-s)) β
  have hW' : MemLp w 2 μ := hW
  have hWvec' : hW'.toLp w=∑ i,β i • F i (1-s) := by
    change hW.toLp _=_
    simpa only [hFvec] using hWvec
  have hgL : MemLp g 2 μ := (hL j s).neg.sub hW'
  have hgVec : hgL.toLp g= -F j s-∑ i,β i • F i (1-s) := by
    change ((hL j s).neg.sub hW').toLp _=_
    rw [MemLp.toLp_sub (hL j s).neg hW',MemLp.toLp_neg (hL j s),hFvec,hWvec']
  have hC (i : Fin C.count) (z : ℂ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (f i z)) UpperHalfPlane.upperHalfPlaneSet :=
    explicit_actual_cusp_force_smooth Γ C i z (hT i)
  have hgC : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ g)
      UpperHalfPlane.upperHalfPlaneSet := by
    have hSum : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ i,β i*ActualPDE.zeroExtendedLift Γ (f i (1-s)) z)
        UpperHalfPlane.upperHalfPlaneSet :=
      ContDiffOn.sum (fun i _ => contDiffOn_const.mul (hC i (1-s)))
    apply ((hC j s).neg.sub hSum).congr
    intro z hz
    simp [ActualPDE.zeroExtendedLift,(show 0<z.im from hz),g,w,Finset.sum_apply]
  let A := laplacian Γ hG
  let TOp := minimalLaplacian Γ (compactCoreGraph_singleValued Γ)
  have hTA : A=TOp.adjoint := laplacian_eq_maximal Γ (compactCoreGraph_singleValued Γ) hG
  have hTG : TOp.graph=compactCoreGraph Γ := operatorFromGraph_graph _ _
  have hTd : Dense (TOp.domain : Set V) := compactCoreGraph_dense Γ
  have hPair : (v,(s*(1-s)) • v+hgL.toLp g)∈(compactCoreGraph Γ).adjoint := by
    have h : (v,(s*(1-s)) • v+hgL.toLp g)∈A.graph := by
      rw [hgVec,←add_sub_assoc,←sub_eq_add_neg]
      exact hGraph
    rwa [hTA,LinearPMap.adjoint_graph_eq_graph_adjoint hTd,hTG] at h
  have hgM := (continuous_of_zeroExtendedLift_continuousOn Γ hgC.continuousOn).measurable
  obtain ⟨u₀,hu₀,hPDE,hRep⟩ :=
    actual_adjoint_forced_vector_has_smooth_section_complex Γ v (s*(1-s)) g ⟨hgC,hgL⟩ hgM hPair
  have he : u₀=u := Measure.eq_of_ae_eq (hRep.trans huRep.symm)
    (continuous_of_zeroExtendedLift_continuousOn Γ hu₀.1.continuousOn) hu
  subst u₀
  refine ⟨hu₀,fun i x y hy => ?_⟩
  dsimp only
  rw [hPDE]
  have hz : ∀ l z, f l z (Cusps.horocyclePoint Γ (C.scaling i) x y)=0 :=
    fun l z => explicit_actual_cusp_force_zero_on_high_horocycle Γ C i l z hT x y hy
  change _ + g (Cusps.horocyclePoint Γ (C.scaling i) x y)=_
  simp [g,w,hz,Finset.sum_apply]

/-- Uniform decay on the true original upper end of the smooth
Eisenstein remainder of any critical column with its physical zero mode. -/
theorem original_forced_cusp_column_high_tail_mass
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (s : ℂ) (eigenvalue : ℝ)
    (hValue : s*(1-s)=(eigenvalue:ℂ)) (β : Fin C.count→ℂ) (i j : Fin C.count)
    {T Y : ℝ} (hT : ∀ k,C.height k<T) (hY : 0<Y) (hYT : T+1<Y)
    (F : Fin C.count→ℂ→V)
    (hF : ∀ k z,(F k z:Q→ℂ)=ᵐ[μ] explicitActualCuspForce Γ C k z T)
    (v : V) (u : Q→ℂ) (hu : Continuous u) (hUr : u=ᵐ[μ] (v:Q→ℂ))
    (hGraph : (v,(s*(1-s)) • v-F j s-∑ k,β k • F k (1-s))∈(laplacian Γ hG).graph)
    (hMean : ∀ y : {y : ℝ // 0<y}, Y≤y.val →
      (∫ x in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling i) x y))=0)
    (hHigh : 1 ≤ 1/4-eigenvalue+4*Real.pi^2*Y^2) (d : ℝ) (hd : 0≤d) :
    (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 (Y*Real.exp d)),
        ‖u p‖^2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*d)*
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y),
        ‖u p‖^2 ∂OrbitSurface.area Γ := by
  obtain ⟨hSm,hPDE⟩ := original_forced_cusp_column_smooth_homogeneous Γ C hG s β j hT F hF v u hu hUr hGraph
  have hFr := atlas_generator_signed_frame Γ C i
  have hYNative : C.height i≤Y := (hT i).le.trans ((lt_add_one T).trans hYT).le
  have hPoint (r x : ℝ) :
      logarithmicCuspPoint Y hY (r,x)=
        Cusps.upperPoint x ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩ := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [logarithmicCuspPoint,Cusps.upperPoint,Complex.exp_re]
  refine actual_cusp_local_homogeneous_tail_mass_decay Γ u (C.scaling i) Y hY (C.generator i) hFr eigenvalue
    ⟨hSm.1.of_le (by simp),hSm.2⟩ (original_atlas_strip_injOn Γ C i hYNative) ?_ ?_ hHigh d hd
  · intro r hr x
    let y : {y : ℝ // 0<y} := ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩
    have hy : Y≤y.val := le_mul_of_one_le_right hY.le (Real.one_le_exp hr)
    have h := hPDE i x y (hYT.trans_le hy)
    dsimp only at h ⊢
    rw [hPoint]
    exact hValue ▸ h
  · intro r hr
    let y : {y : ℝ // 0<y} := ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩
    have hy : Y≤y.val := le_mul_of_one_le_right hY.le (Real.one_le_exp hr)
    unfold actualRadialCoefficient actualCircleCoefficient
    simp only [circleMode_zero,map_one,one_mul,actualLogCuspPullback]
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
    simp_rw [hPoint r]
    exact hMean y hy

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
