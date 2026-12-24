import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletGradientL2
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

/-! The closed Hilbert graph of the original open-core Dirichlet form.
The two gradient coordinates retain the full physical Dirichlet density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1 WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option quotPrecheck false
local notation "ν" => (Measure.restrict (volume : Measure ℍ) (OrbitSurface.fundamentalDomain Γ))

abbrev CoreFormAmbient (M : Set (ActualPDE.Surface Γ)) := WithLp 2 (CoreL2 M × CoreGradientL2 Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem planeLift_add (u v : ActualPDE.Surface Γ → ℂ) :
    planeLift Γ (u+v) = planeLift Γ u + planeLift Γ v := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [planeLift,ActualPDE.zeroExtendedLift,hp]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem planeLift_smul (a : ℂ) (u : ActualPDE.Surface Γ → ℂ) :
    planeLift Γ (a • u) = a • planeLift Γ u := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [planeLift,ActualPDE.zeroExtendedLift,hp]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem planeLift_zero : planeLift Γ (0 : ActualPDE.Surface Γ → ℂ) = 0 := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [planeLift,ActualPDE.zeroExtendedLift,hp]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem weakGradient_add_original {u v : ActualPDE.Surface Γ → ℂ} {ax ay bx by' : Plane → ℂ}
    (hu : IsWeakGradient Γ u ax ay) (hv : IsWeakGradient Γ v bx by') :
    IsWeakGradient Γ (u+v) (ax+bx) (ay+by') := by
  unfold IsWeakGradient
  rw [planeLift_add]
  exact weak_gradient_add (isOpen_lt continuous_const continuous_snd) hu hv

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem weakGradient_smul_original (c : ℂ) {u : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ}
    (hu : IsWeakGradient Γ u gx gy) : IsWeakGradient Γ (c • u) (c • gx) (c • gy) := by
  unfold IsWeakGradient
  rw [planeLift_smul]
  exact weak_gradient_smul c hu

private theorem memberLp_add_weighted {g h : Plane → ℂ}
    (hg : MemLp (coreWeightedDerivative g) 2 ν) (hh : MemLp (coreWeightedDerivative h) 2 ν) :
    MemLp (coreWeightedDerivative (g+h)) 2 ν := by
  rw [coreWeightedDerivative_add]
  exact hg.add hh

private theorem memberLp_smul_weighted (c : ℂ) {g : Plane → ℂ}
    (hg : MemLp (coreWeightedDerivative g) 2 ν) : MemLp (coreWeightedDerivative (c • g)) 2 ν := by
  rw [coreWeightedDerivative_smul]
  exact hg.const_smul c

private theorem weightedDerivative_toLp_add {g h : Plane → ℂ}
    (hg : MemLp (coreWeightedDerivative g) 2 ν) (hh : MemLp (coreWeightedDerivative h) 2 ν) :
    (memberLp_add_weighted hg hh).toLp (coreWeightedDerivative (g+h)) =
      hg.toLp (coreWeightedDerivative g) + hh.toLp (coreWeightedDerivative h) := by
  exact (MemLp.toLp_congr _ (hg.add hh) (Eventually.of_forall (congrFun (coreWeightedDerivative_add g h)))).trans
    (MemLp.toLp_add hg hh)

private theorem weightedDerivative_toLp_smul (c : ℂ) {g : Plane → ℂ}
    (hg : MemLp (coreWeightedDerivative g) 2 ν) :
    (memberLp_smul_weighted c hg).toLp (coreWeightedDerivative (c • g)) =
      c • hg.toLp (coreWeightedDerivative g) := by
  exact (MemLp.toLp_congr _ (hg.const_smul c) (Eventually.of_forall (congrFun (coreWeightedDerivative_smul c g)))).trans
    (MemLp.toLp_const_smul c hg)

private def smoothCoreFormVector (M : Set (ActualPDE.Surface Γ))
    (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
    (gx gy : Plane → ℂ) (hX : MemLp (coreWeightedDerivative gx) 2 ν)
    (hY : MemLp (coreWeightedDerivative gy) 2 ν) : CoreFormAmbient M :=
  WithLp.toLp 2 ((hf.2.mono_measure Measure.restrict_le_self).toLp f,
    weightedGradientVector Γ gx gy hX hY)

private def smoothCoreFormSet (M : Set (ActualPDE.Surface Γ)) : Set (CoreFormAmbient M) :=
  {p | ∃ (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f),
    HasCompactSupport f ∧ tsupport f ⊆ interior M ∧
      ∃ (gx gy : Plane → ℂ) (hX : MemLp (coreWeightedDerivative gx) 2 ν)
        (hY : MemLp (coreWeightedDerivative gy) 2 ν),
        IsWeakGradient Γ f gx gy ∧ p = smoothCoreFormVector M f hf gx gy hX hY}

set_option maxHeartbeats 350000 in
private theorem zero_mem_smoothCoreFormSet (M : Set (ActualPDE.Surface Γ)) :
    (0 : CoreFormAmbient M) ∈ smoothCoreFormSet M := by
  let f : ActualPDE.Surface Γ → ℂ := 0
  let z : Plane → ℂ := 0
  have hf : ActualPDE.IsSmoothSquareIntegrable Γ f := CriticalTrials.smoothSquareIntegrable_zero Γ
  have hs : tsupport f = ∅ := tsupport_zero
  have hInside : tsupport f ⊆ interior M := by
    rw [hs]
    exact empty_subset _
  have hc : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rw [hs]
    exact isCompact_empty
  have hD : coreWeightedDerivative z = 0 := by
    funext p
    exact mul_zero _
  have h0 : MemLp (0 : ℍ → ℂ) 2 ν := MemLp.zero
  have hMem : MemLp (coreWeightedDerivative z) 2 ν := by
    rw [hD]
    exact h0
  have hWeak : IsWeakGradient Γ f z z := by
    change IsWeakGradient Γ 0 0 0
    unfold IsWeakGradient
    rw [planeLift_zero]
    exact weakGradientOn_const upperPlane 0
  have hLp : hMem.toLp (coreWeightedDerivative z) = (0 : CoreDerivativeL2 Γ) :=
    (MemLp.toLp_congr hMem h0 (Eventually.of_forall (congrFun hD))).trans (MemLp.toLp_zero h0)
  let hR : MemLp f 2 ((ActualPDE.surfaceArea Γ).restrict (interior M)) :=
    hf.2.mono_measure Measure.restrict_le_self
  have hF0 : hR.toLp f = (0 : CoreL2 M) := MemLp.toLp_zero hR
  have hPair : (0 : CoreFormAmbient M) = smoothCoreFormVector M f hf z z hMem hMem := by
    change 0 = WithLp.toLp 2 (hR.toLp f, WithLp.toLp 2
      (hMem.toLp (coreWeightedDerivative z), hMem.toLp (coreWeightedDerivative z)))
    rw [hF0,hLp]
    rfl
  exact ⟨f,hf,hc,hInside,z,z,hMem,hMem,hWeak,hPair⟩

set_option maxHeartbeats 300000 in
/-- The graph of the actual smooth compact-interior form core in its
physical function and gradient Hilbert coordinates. -/
def smoothCoreFormGraph (M : Set (ActualPDE.Surface Γ)) : Submodule ℂ (CoreFormAmbient M) where
  carrier := smoothCoreFormSet M
  zero_mem' := zero_mem_smoothCoreFormSet M
  add_mem' := by
    rintro p q ⟨u,hu,huc,hus,ax,ay,haX,haY,ha,rfl⟩ ⟨v,hv,hvc,hvs,bx,by',hbX,hbY,hb,rfl⟩
    refine ⟨u+v,CriticalTrials.smoothSquareIntegrable_add Γ u v hu hv,huc.add hvc,
      (tsupport_add u v).trans (union_subset hus hvs),ax+bx,ay+by',memberLp_add_weighted haX hbX,
      memberLp_add_weighted haY hbY,weakGradient_add_original ha hb,?_⟩
    apply WithLp.ofLp_injective 2
    simp only [smoothCoreFormVector, WithLp.ofLp_add, WithLp.ofLp_toLp]
    apply Prod.ext
    · exact (MemLp.toLp_add (hu.2.mono_measure Measure.restrict_le_self)
        (hv.2.mono_measure Measure.restrict_le_self)).symm
    · apply WithLp.ofLp_injective 2
      simp only [weightedGradientVector, WithLp.ofLp_toLp]
      exact Prod.ext (weightedDerivative_toLp_add haX hbX).symm (weightedDerivative_toLp_add haY hbY).symm
  smul_mem' := by
    rintro c p ⟨u,hu,huc,hus,gx,gy,hX,hY,hWeak,rfl⟩
    refine ⟨c • u,CriticalTrials.smoothSquareIntegrable_smul Γ c u hu,(huc.smul_left (f := fun _ => c)),
      ((tsupport_smul_subset_right (fun _ => c) u).trans hus : tsupport (c • u) ⊆ _),c • gx,c • gy,
      memberLp_smul_weighted c hX,memberLp_smul_weighted c hY,weakGradient_smul_original c hWeak,?_⟩
    apply WithLp.ofLp_injective 2
    simp only [smoothCoreFormVector, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    apply Prod.ext
    · exact (MemLp.toLp_const_smul c (hu.2.mono_measure Measure.restrict_le_self)).symm
    · apply WithLp.ofLp_injective 2
      simp only [weightedGradientVector, WithLp.ofLp_toLp]
      exact Prod.ext (weightedDerivative_toLp_smul c hX).symm (weightedDerivative_toLp_smul c hY).symm

/-- The closed complex Hilbert space of the original Dirichlet form.
Both coordinates use the literal area and gradient of the same core. -/
def closedCoreFormGraph (M : Set (ActualPDE.Surface Γ)) : Submodule ℂ (CoreFormAmbient M) :=
  (smoothCoreFormGraph M).topologicalClosure

instance closedCoreFormGraph_complete (M : Set (ActualPDE.Surface Γ)) :
    CompleteSpace (closedCoreFormGraph M) :=
  (Submodule.isClosed_topologicalClosure (smoothCoreFormGraph M)).completeSpace_coe

/-- Complex sesquilinear Dirichlet polarization on the closed actual
form space, using the two actual integrated weak derivatives. -/
def actualDirichletPolarization (M : Set (ActualPDE.Surface Γ))
    (u v : closedCoreFormGraph M) : ℂ := inner ℂ (u : CoreFormAmbient M).snd (v : CoreFormAmbient M).snd


local notation "area" => ActualPDE.surfaceArea Γ

/-- Smooth test functions give points of the graph with their original
core mass and their exact physical weak energy. -/
theorem exists_smoothCoreFormGraph_vector (M : Set (ActualPDE.Surface Γ))
    (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior M) (hE : weakEnergy Γ f < ⊤) :
    ∃ p : CoreFormAmbient M, p ∈ smoothCoreFormGraph M ∧
      p.fst = (hf.2.mono_measure Measure.restrict_le_self).toLp f ∧
      weakEnergy Γ f = ENNReal.ofReal (‖p.snd‖^2) := by
  obtain ⟨gx,gy,hGrad⟩ := exists_gradient_of_weakEnergy_lt_top hE
  obtain ⟨hX,hY⟩ := original_weak_gradient_components_memLp Γ hGrad hE
  refine ⟨smoothCoreFormVector M f hf gx gy hX hY,⟨f,hf,hc,hs,gx,gy,hX,hY,hGrad,rfl⟩,rfl,?_⟩
  rw [weakEnergy_eq_gradientEnergy Γ hGrad]
  exact (weightedGradientVector_norm_sq Γ gx gy hX hY).symm

/-- Every smooth graph point comes from an actual compact-interior
smooth test with exactly the recorded mass and energy. -/
theorem smoothCoreFormGraph_exists_test (M : Set (ActualPDE.Surface Γ))
    {p : CoreFormAmbient M} (hp : p ∈ smoothCoreFormGraph M) :
    ∃ (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f),
      HasCompactSupport f ∧ tsupport f ⊆ interior M ∧
      p.fst = (hf.2.mono_measure Measure.restrict_le_self).toLp f ∧
      weakEnergy Γ f = ENNReal.ofReal (‖p.snd‖^2) := by
  obtain ⟨f,hf,hc,hs,gx,gy,hX,hY,hGrad,rfl⟩ := hp
  refine ⟨f,hf,hc,hs,rfl,?_⟩
  rw [weakEnergy_eq_gradientEnergy Γ hGrad]
  exact (weightedGradientVector_norm_sq Γ gx gy hX hY).symm

/-- The smooth form graph tests the identical ambient class under the
original zero extension. Its exact gradient identity uses the registered
dictionary of the ambient complete-surface operator. -/
theorem smoothCoreFormGraph_dual_energy (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {p : CoreFormAmbient M} (hp : p ∈ smoothCoreFormGraph M) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (coreZeroExtension M p.fst) =
      ENNReal.ofReal (‖p.snd‖ ^ 2) := by
  obtain ⟨f,hf,_,hs,gx,gy,hX,hY,hGrad,rfl⟩ := hp
  have hExt : coreZeroExtension M (smoothCoreFormVector M f hf gx gy hX hY).fst = hf.2.toLp f := by
    exact coreZeroExtension_toLp_of_supported M f hf.2 (hf.2.mono_measure (Measure.restrict_le_self (s := interior M)))
      (Eventually.of_forall fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
  rw [hExt, ApprovedClassical.actual_form_dictionary Γ hG f hf.2, weakEnergy_eq_gradientEnergy Γ hGrad]
  exact (weightedGradientVector_norm_sq Γ gx gy hX hY).symm

/-- The polarized form's exact diagonal, in the same Hilbert norm used
to form the closed graph. -/
theorem actualDirichletPolarization_diagonal (M : Set (ActualPDE.Surface Γ))
    (u : closedCoreFormGraph M) :
    (actualDirichletPolarization M u u).re = ‖(u : CoreFormAmbient M).snd‖^2 := by
  unfold actualDirichletPolarization
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u : CoreFormAmbient M).snd).symm

/-- The mass inclusion of the polarized form Hilbert space. -/
def coreFormProjection (M : Set (ActualPDE.Surface Γ)) :
    closedCoreFormGraph M →L[ℂ] CoreL2 M :=
  (WithLp.fstL 2 ℂ (CoreL2 M) (CoreGradientL2 Γ)).comp (closedCoreFormGraph M).subtypeL

theorem coreFormProjection_apply (M : Set (ActualPDE.Surface Γ)) (u : closedCoreFormGraph M) :
    coreFormProjection M u = (u : CoreFormAmbient M).fst := rfl

/-- Density for the actual form inclusion in the original core L². -/
theorem coreFormProjection_dense (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    DenseRange (coreFormProjection M) := by
  apply (ActualOperator.compactInteriorTests_dense Γ (interior M) isOpen_interior).mono
  rintro u ⟨f,hR,hFu,hf,hc,hs⟩
  have hE := actual_compact_smooth_weakEnergy_finite hG f hf hc
  obtain ⟨p,hp,hEq,_⟩ := exists_smoothCoreFormGraph_vector M f hf hc hs hE
  exact ⟨⟨p,(smoothCoreFormGraph M).le_topologicalClosure hp⟩,hEq.trans hFu⟩

end WP.V5.Stage1.DenseCuspZero
