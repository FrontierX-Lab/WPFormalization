import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainWeakGraph
import Papers.WP.Proof.Spectral.OriginalWeakForm.BoundedL2Pullback
import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalWeakPairFolding
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! Dense mass range of the actual domain weak graph. Restriction of the
already dense ambient compact smooth core gives genuine weak derivatives
on the domain interior, with no boundary regularization assertion. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.CriticalTrials
open WP.V5.Spectral.OriginalWeakForm WP.V5.Task2.CriticalMoving ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem restrict_ambientLift (f : ActualPDE.Surface Γ → ℂ) :
    EqOn (domainPlaneLift Γ C hI (f ∘ Subtype.val)) (planeLift Γ f) (planeInterior C) := by
  intro p hp
  obtain ⟨hp₀,hpI⟩ := hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp₀⟩
  change domainPlaneLift Γ C hI (f ∘ Subtype.val) (z.re,z.im) = planeLift Γ f (z.re,z.im)
  rw [domainPlaneLift_coords, Function.comp_apply, projection_val_of_mem Γ C (basePoint C hI) z (interior_subset hpI)]
  change f (OrbitSurface.projection Γ z) = ActualPDE.zeroExtendedLift Γ f (z : ℂ)
  exact (zeroExtendedLift_coe Γ f z).symm

set_option maxHeartbeats 1700000 in
/-- The first coordinate of the original domain weak graph is dense in its
literal canonical domain `L²` space. -/
theorem dense_domainWeakGraph_mass (hInv : Invariant Γ C) (hc : IsClosed C) :
    Dense {x : DomainL2 Γ C | ∃ y, (x,y) ∈ domainWeakGraph Γ C hI} := by
  classical
  intro x
  let T := imageDomain Γ C
  let ι : Space Γ C → ActualPDE.Surface Γ := Subtype.val
  let f : Space Γ C → ℂ := x
  let hf : MemLp f 2 (canonicalArea Γ C) := Lp.memLp x
  have hfX : hf.toLp f = x := Lp.ext hf.coeFn_toLp
  let F (q : ActualPDE.Surface Γ) := if h : q ∈ T then f ⟨q,h⟩ else 0
  have hFf : F ∘ ι = f := by
    funext q
    exact dite_eq_left q.2
  have hTs : MeasurableSet T := (imageDomain_closed Γ C hInv hc).measurableSet
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hTs
  have hMap : Measure.map ι (canonicalArea Γ C) = (ActualPDE.surfaceArea Γ).restrict T :=
    canonicalArea_map Γ C hInv hc
  have hFR : MemLp F 2 ((ActualPDE.surfaceArea Γ).restrict T) := by
    rw [← hMap, hι.memLp_map_measure_iff, hFf]
    exact hf
  have hF : MemLp F 2 (ActualPDE.surfaceArea Γ) := by
    have h := (memLp_indicator_iff_restrict hTs).mpr hFR
    exact h.ae_eq (Eventually.of_forall fun q => by by_cases hq : q ∈ T <;> simp [F,hq])
  have hAmbientDense := compactCoreGraph_dense Γ (hF.toLp F)
  obtain ⟨a,ha,haF⟩ := mem_closure_iff_seq_limit.mp hAmbientDense
  have hPairs (n : ℕ) : ∃ p : compactCoreGraph Γ, p.val.1 = a n := by
    obtain ⟨p,hp,he⟩ := ha n
    exact ⟨⟨p,hp⟩,he⟩
  choose p hp using hPairs
  have hRaw (n : ℕ) := (compactCoreGraph_mem_iff Γ (p n).val).mp (p n).property
  choose U V hU hV hC hD hUP hVP using hRaw
  have hMass : Tendsto (fun n => (hU n).2.toLp (U n)) atTop (𝓝 (hF.toLp F)) := by
    simpa only [hUP, hp] using haF
  have hMapLe : Measure.map ι (canonicalArea Γ C) ≤ (1 : ℝ≥0∞) • ActualPDE.surfaceArea Γ := by
    rw [hMap, one_smul]
    exact Measure.restrict_le_self
  obtain ⟨hL,hLf,hLoc⟩ := boundedPullback_tendstoLp ι hι.measurable 1 (by simpa using hMapLe)
    U F (fun n => (hU n).2) hF hMass
  have hx : hLf.toLp (F ∘ ι) = x := by
    exact (MemLp.toLp_congr hLf hf (Eventually.of_forall fun q => congrFun hFf q)).trans hfX
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => (hL n).toLp (U n ∘ ι), fun n => ?_, hx ▸ hLoc⟩
  have hUS : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (U n)) UpperHalfPlane.upperHalfPlaneSet := (hU n).1.of_le (by simp)
  let gx p := fderiv ℝ (planeLift Γ (U n)) p (1, 0)
  let gy p := fderiv ℝ (planeLift Γ (U n)) p (0, 1)
  have hG : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (U n ∘ ι)) gx gy := by
    apply weakGradientOn_congr_function (planeInterior_isOpen C).measurableSet (restrict_ambientLift Γ C hI (U n)).symm
    have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    exact weakGradientOn_mono (fun p hp => hp.1) (weakGradientOn_of_C1 hO _ (contDiffOn_planeLift_one Γ (U n) hUS))
  let hG₀ := closedDifferentialGraph_singleValued Γ
  obtain ⟨hLP,_⟩ := normalizedLiftGradient_core_energy Γ hG₀ (p n) (hU n) (hV n) (hC n) (hD n) (hUP n) (hVP n)
  have hE : normalizedWeakGradient gx gy = normalizedLiftGradient Γ (U n) := funext
    (normalizedPlaneDerivative_planeLift Γ (U n) hUS)
  have hLP' : MemLp (normalizedWeakGradient gx gy) 2 (domainGradientMeasure Γ C) := by
    rw [hE]
    exact hLP.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  exact ⟨hLP'.toLp (normalizedWeakGradient gx gy),
    (mem_domainWeakGraph_iff Γ C hI _).mpr ⟨U n ∘ ι,hL n,gx,gy,hG,hLP',rfl,rfl⟩⟩

end WP.V5.Spectral.OriginalNeumannForm
