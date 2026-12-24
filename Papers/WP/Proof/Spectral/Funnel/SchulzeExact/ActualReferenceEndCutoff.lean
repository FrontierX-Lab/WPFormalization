import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndCutoffOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndCutoffGraphBound
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCoreCutoffDefect
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts

/-! The actual complete surface-to-end cutoff satisfies its original
closed Laplacian graph at the fixed negative inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ContDiff NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.CriticalTrials WP.V5.Stage1.FermiCollar

variable (H G : Subgroup SL(2,ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- A genuine bounded smooth end cutoff has its exact closed-graph
commutator at the original negative reference inverse. The norm depends
only on the physical first and second derivatives of the same cutoff. -/
theorem exists_actual_reference_end_cutoff_defect
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : ActualPDE.Surface H → ℂ) (M : ℝ≥0) (L D : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H χ) ActualPDE.upperHalfPlaneSet)
    (hχBound : ∀ x ∈ OrbitSurface.projection H '' V, ‖χ x‖ ≤ M)
    (K : Set (ActualPDE.Surface H)) (hχK : tsupport χ ⊆ K)
    (hKB : K ⊆ OrbitSurface.projection H '' V)
    (hK : Topology.IsClosedEmbedding
      (fun p : K => SubgroupLoops.inclusion H G hHG p.val))
    (hLap : ∀ z : ℍ, ‖ActualPDE.positiveHyperbolicExpression H χ z‖ ≤ L)
    (hDX : ∀ z : ℍ, z.im * ‖chartDirectionalDerivative 1
      (ActualPDE.zeroExtendedLift H χ) (z : ℂ)‖ ≤ D)
    (hDY : ∀ z : ℍ, z.im * ‖chartDirectionalDerivative Complex.I
      (ActualPDE.zeroExtendedLift H χ) (z : ℂ)‖ ≤ D)
    (R₀ : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space G)
    (hR₀ : ∀ f : ActualPDE.L2Space G, ∃ h : R₀ f ∈ (laplacian G gG).domain,
      laplacian G gG ⟨R₀ f,h⟩ - (-1 : ℂ) • R₀ f = f) :
    ∃ T C : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H,
      ‖T‖ ≤ (M : ℝ) ∧ ‖C‖ ≤ Real.sqrt (2*(2*L^2+16*D^2)) ∧
      (∀ u : ActualPDE.L2Space G, T u =ᵐ[ActualPDE.surfaceArea H]
        fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)) ∧
      ∀ f : ActualPDE.L2Space G, ∃ h : T (R₀ f) ∈ (laplacian H gH).domain,
        laplacian H gH ⟨T (R₀ f),h⟩ =
          T (laplacian G gG ⟨R₀ f,(hR₀ f).choose⟩) + C f := by
  let B := OrbitSurface.projection H '' V
  let C := OrbitSurface.projection G '' V
  let e := SubgroupLoops.inclusion H G hHG
  let μ := ActualPDE.surfaceArea H
  let ν := ActualPDE.surfaceArea G
  let W := 2*L^2+16*D^2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hB : MeasurableSet B := ((OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hOpen).measurableSet
  have hOff (x : ActualPDE.Surface H) (hx : x ∉ B) : χ x = 0 := by
    by_contra he
    exact hx (hKB (hχK (subset_tsupport χ he)))
  have hχC := actual_complex_surface_continuous H χ (hχ.of_le (by simp))
  obtain ⟨T,hNorm,hRead⟩ := exists_original_end_cutoff_operator H G hHG V hOpen hV hLift
    χ hχC.measurable M hOff hχBound
  have he : MeasurePreserving e (μ.restrict B) (ν.restrict C) :=
    end_inclusion_measurePreserving H G hHG V hOpen hV hLift
  have hQP : Measure.QuasiMeasurePreserving e (μ.restrict B) ν :=
    he.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hRaw (f : ActualPDE.Surface G → ℂ) (hf : MemLp f 2 ν) :
      T (hf.toLp f) =ᵐ[μ] fun x => χ x * f (e x) := by
    have hF := (ae_restrict_iff' hB).mp (hQP.ae hf.coeFn_toLp)
    filter_upwards [hRead (hf.toLp f),hF] with x hx hEq
    rw [hx]
    by_cases hxB : x ∈ B
    · exact congrArg (fun q : ℂ => χ x * q) (hEq hxB)
    · rw [hOff x hxB,zero_mul,zero_mul]
  let A := laplacian G gG
  let A' := laplacian H gH
  have hCore : (A.graph : Set (ActualPDE.L2Space G × ActualPDE.L2Space G)) =
      closure (compactCoreGraph G : Set (ActualPDE.L2Space G × ActualPDE.L2Space G)) := by
    rw [laplacian_graph]
    rfl
  have hTest (p : compactCoreGraph G) : ∃ h : T p.val.1 ∈ A'.domain,
      ‖A' ⟨T p.val.1,h⟩ - T p.val.2‖ ≤ Real.sqrt (2*W) * ‖p.val.2 - (-1 : ℂ) • p.val.1‖ := by
    obtain ⟨u,v,hu,hv,hcu,hΔ,hU,hV⟩ := (compactCoreGraph_mem_iff G p.val).mp p.property
    let f (x : ActualPDE.Surface H) := χ x * u (e x)
    have hfK : HasCompactSupport f :=
      hasCompactSupport_end_cutoff_pullback H G hHG u hcu χ K hχK hK
    have hfTrans : tsupport f ⊆ tsupport χ := by
      change tsupport (χ * fun x => u (e x)) ⊆ tsupport χ
      exact tsupport_mul_subset_left
    have hfLift : ActualPDE.zeroExtendedLift H f =
      ActualPDE.zeroExtendedLift H χ * ActualPDE.zeroExtendedLift G u := by
      funext w
      by_cases hw : 0 < w.im
      · simp only [f,e,ActualPDE.zeroExtendedLift,dif_pos hw,Pi.mul_apply,
          SubgroupLoops.inclusion_projection]
      · simp only [ActualPDE.zeroExtendedLift,dif_neg hw,Pi.mul_apply,mul_zero]
    have hfS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H f) ActualPDE.upperHalfPlaneSet := by
      rw [hfLift]
      exact hχ.mul hu.1
    have hfC := actual_complex_surface_continuous H f (hfS.of_le (by simp))
    have hf : ActualPDE.IsSmoothSquareIntegrable H f := ⟨hfS,hfC.memLp_of_hasCompactSupport hfK⟩
    obtain ⟨g,hgC,_,hg,hΔg⟩ := exists_actual_compact_laplacian H f hfS hfK
    have hPair : (hf.2.toLp f,hg.toLp g) ∈ A'.graph := by
      rw [laplacian_graph]
      apply subset_closure
      exact Submodule.subset_span ⟨f,g,hf,hg,hfK,hΔg,rfl,rfl⟩
    have hTf : hf.2.toLp f = T p.val.1 := by
      apply Lp.ext
      rw [← hU]
      exact hf.2.coeFn_toLp.trans (hRaw u hu.2).symm
    obtain ⟨a,ha,haG⟩ := A'.mem_graph_iff.mp hPair
    have haT : a.val = T p.val.1 := ha.trans hTf
    let hDom : T p.val.1 ∈ A'.domain := haT ▸ a.property
    have hSame : (⟨T p.val.1,hDom⟩ : A'.domain) = a := Subtype.ext haT.symm
    refine ⟨hDom,?_⟩
    rw [hSame,haG]
    let d (x : ActualPDE.Surface H) := g x - χ x * v (e x)
    have hvC : Continuous v := by
      apply (OrbitSurface.continuous_iff G v).mpr
      simpa only [Function.comp_def,← hΔ] using actual_positive_expression_continuous G u hu.1
    have hdC : Continuous d := hgC.sub (hχC.mul (hvC.comp e.continuous))
    have hdOff (x : ActualPDE.Surface H) (hx : x ∉ B) : d x = 0 := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H x
      have hz : OrbitSurface.projection H z ∉ tsupport f :=
        fun h => hx (hKB (hχK (hfTrans h)))
      have hZero := positive_expression_off_support H f z hz
      rw [hΔg] at hZero
      simp only [d,hZero,hOff _ hx,zero_mul,sub_zero]
    have hPoint (x : ActualPDE.Surface H) (hx : x ∈ B) :
        ‖d x‖^2 ≤ W * (‖u (e x)‖^2 +
          WP.V5.Stage1.FermiCollar.complexSurfaceGradientDensity G u (hu.1.of_le (by simp)) (e x)) := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H x
      have hp := original_end_cutoff_defect_pointwise_bound H G hHG u v hu hΔ χ
        (hχ.of_le (by simp)) z L D hL hD (hLap z) (hDX z) (hDY z)
      change ‖ActualPDE.positiveHyperbolicExpression H f z -
        χ (OrbitSurface.projection H z) * v (OrbitSurface.projection G z)‖^2 ≤ _ at hp
      rw [hΔg] at hp
      simpa only [d,e,SubgroupLoops.inclusion_projection] using hp
    obtain ⟨hd,hEstimate⟩ :=
      original_measured_end_defect_graph_bound H G hHG B C hB he u v hu hv hΔ d
        hdC.aestronglyMeasurable hdOff W hW hPoint
    have hDd : hg.toLp g - T p.val.2 = hd.toLp d := by
      apply Lp.ext
      rw [← hV]
      filter_upwards [hg.coeFn_toLp,hRaw v hv,hd.coeFn_toLp,
        Lp.coeFn_sub (hg.toLp g) (T (hv.toLp v))] with x hg₀ hv₀ hd₀ hx
      rw [hx]
      change hg.toLp g x - T (hv.toLp v) x = hd.toLp d x
      rw [hg₀,hv₀,hd₀]
    rw [hDd]
    have hpA : p.val ∈ A.graph := by
      change p.val ∈ (A.graph : Set (ActualPDE.L2Space G × ActualPDE.L2Space G))
      rw [hCore]
      exact subset_closure p.property
    obtain ⟨q,hq,hqA⟩ := A.mem_graph_iff.mp hpA
    have hInner : 0 ≤ (inner ℂ p.val.1 p.val.2).re := by
      rw [← hq,← hqA]
      exact actual_laplacian_nonnegative G gG q
    have hSqrt : (Real.sqrt (2*W))^2 = 2*W := Real.sq_sqrt (by positivity)
    have hShift : ‖p.val.1‖^2 + ‖p.val.2‖^2 ≤ ‖p.val.2 - (-1 : ℂ) • p.val.1‖^2 := by
      rw [neg_smul,one_smul,sub_neg_eq_add,
        show p.val.2 + p.val.1 = p.val.1 + p.val.2 from add_comm _ _,norm_add_sq (𝕜 := ℂ)]
      change 0 ≤ RCLike.re (inner ℂ p.val.1 p.val.2) at hInner
      linarith only [hInner]
    rw [hU,hV] at hEstimate
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,hSqrt]
    refine hEstimate.trans ?_
    calc
      _ ≤ W * (2 * ‖p.val.2 - (-1 : ℂ) • p.val.1‖^2) := by
        apply mul_le_mul_of_nonneg_left _ hW
        nlinarith only [hShift,sq_nonneg (‖p.val.1‖-‖p.val.2‖),sq_nonneg ‖p.val.1‖,
          sq_nonneg ‖p.val.2‖]
      _ = _ := by ring
  obtain ⟨D₀,hD₀,_,hGraph⟩ :=
    exists_reference_cutoff_defect_of_compact_graph_bound A A' (compactCoreGraph G) hCore
      (laplacian_isClosed H gH) (-1) R₀ T hR₀ _ (Real.sqrt_nonneg _) hTest
  exact ⟨T,D₀,hNorm,hD₀,hRead,hGraph⟩

end WP.V5.Spectral.SchulzeExact
