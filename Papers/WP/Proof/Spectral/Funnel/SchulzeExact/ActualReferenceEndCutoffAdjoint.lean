import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndCutoffAdjoint
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SupportedEndTransportNorm

/-! The reverse original end cutoff is the Hilbert adjoint of the
measured forward cutoff and has its own exact closed graph defect. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ContDiff NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.CriticalTrials WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The adjoint cutoff transports the genuine model graph onto the
original surface graph. The reverse commutator has the same uniform
bound as the actual model multiplier. -/
theorem exists_actual_reference_end_cutoff_adjoint_defect
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : ActualPDE.Surface H → ℂ) (M : ℝ≥0) (L D : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H χ) ActualPDE.upperHalfPlaneSet)
    (hχReal : ∀ x, star (χ x) = χ x)
    (hχBound : ∀ x ∈ OrbitSurface.projection H '' V, ‖χ x‖ ≤ M)
    (hχSupp : tsupport χ ⊆ OrbitSurface.projection H '' V)
    (hLap : ∀ z : ℍ, ‖ActualPDE.positiveHyperbolicExpression H χ z‖ ≤ L)
    (hDX : ∀ z : ℍ, z.im * ‖chartDirectionalDerivative 1
      (ActualPDE.zeroExtendedLift H χ) (z : ℂ)‖ ≤ D)
    (hDY : ∀ z : ℍ, z.im * ‖chartDirectionalDerivative Complex.I
      (ActualPDE.zeroExtendedLift H χ) (z : ℂ)‖ ≤ D)
    (T : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ u : ActualPDE.L2Space G, T u =ᵐ[ActualPDE.surfaceArea H]
      fun x => χ x * u (SubgroupLoops.inclusion H G hHG x))
    (R₀ : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H)
    (hR₀ : ∀ f : ActualPDE.L2Space H, ∃ h : R₀ f ∈ (laplacian H gH).domain,
      laplacian H gH ⟨R₀ f,h⟩ - (-1 : ℂ) • R₀ f = f)
    (hL₀ : ∀ u : (laplacian H gH).domain,
      R₀ (laplacian H gH u - (-1 : ℂ) • (u : ActualPDE.L2Space H)) = (u : ActualPDE.L2Space H)) :
    ∃ C : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space G,
      ‖C‖ ≤ Real.sqrt (2*(2*L^2+16*D^2)) ∧
      ∀ f : ActualPDE.L2Space H, ∃ h : T.adjoint (R₀ f) ∈ (laplacian G gG).domain,
        laplacian G gG ⟨T.adjoint (R₀ f),h⟩ =
          T.adjoint (laplacian H gH ⟨R₀ f,(hR₀ f).choose⟩) + C f := by
  let B := OrbitSurface.projection H '' V
  let C := OrbitSurface.projection G '' V
  let μ := ActualPDE.surfaceArea H
  let ν := ActualPDE.surfaceArea G
  let Q := Real.sqrt (2*(2*L^2+16*D^2))
  let A := laplacian H gH
  let A' := laplacian G gG
  have hB : IsOpen B := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _ hOpen
  have hC : IsOpen C := (OrbitSurface.isOpenQuotientMap_projection G).isOpenMap _ hOpen
  obtain ⟨E,hE,hMP,hLocal,_⟩ := exists_original_end_bilateral_transport H G hHG V hOpen hV hLift
  have hχC := actual_complex_surface_continuous H χ (hχ.of_le (by simp))
  have hOff (x : ActualPDE.Surface H) (hx : x ∉ B) : χ x = 0 := by
    by_contra he
    exact hx (hχSupp (subset_tsupport χ he))
  have hId (x : ActualPDE.Surface H) : SubgroupLoops.inclusion H H le_rfl x = x := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H x
    exact SubgroupLoops.inclusion_projection H H le_rfl z
  have hClosed : Topology.IsClosedEmbedding
      (fun x : tsupport χ => SubgroupLoops.inclusion H H le_rfl x.val) := by
    have he : (fun x : tsupport χ => SubgroupLoops.inclusion H H le_rfl x.val) = Subtype.val :=
      funext fun x => hId x.val
    rw [he]
    exact (isClosed_tsupport χ).isClosedEmbedding_subtypeVal
  obtain ⟨S,J,_,hJ,hS,hJGraph⟩ := exists_actual_reference_end_cutoff_defect H H le_rfl
    gH gH V hOpen hV (fun _ _ _ _ he => he) χ M L D hL hD hχ hχBound
    (tsupport χ) subset_rfl hχSupp hClosed hLap hDX hDY R₀ hR₀
  have hSRaw (u : ActualPDE.Surface H → ℂ) (hu : MemLp u 2 μ) :
      S (hu.toLp u) =ᵐ[μ] fun x => χ x * u x := by
    filter_upwards [hS (hu.toLp u),hu.coeFn_toLp] with x hx hu₀
    rwa [hId x,hu₀] at hx
  have hCore : (A.graph : Set (ActualPDE.L2Space H × ActualPDE.L2Space H)) =
      closure (compactCoreGraph H : Set (ActualPDE.L2Space H × ActualPDE.L2Space H)) := by
    rw [laplacian_graph]
    rfl
  have hTest (p : compactCoreGraph H) : ∃ h : T.adjoint p.val.1 ∈ A'.domain,
      ‖A' ⟨T.adjoint p.val.1,h⟩ - T.adjoint p.val.2‖ ≤ Q * ‖p.val.2 - (-1 : ℂ) • p.val.1‖ := by
    obtain ⟨u,v,hu,hv,hcu,hΔ,hU,hV₀⟩ := (compactCoreGraph_mem_iff H p.val).mp p.property
    let f (x : ActualPDE.Surface H) := χ x * u x
    let k (x : ActualPDE.Surface H) := χ x * v x
    have hfK : HasCompactSupport f := hcu.mul_left
    have hSuppF : tsupport f ⊆ B := tsupport_mul_subset_left.trans hχSupp
    have hfLift : ActualPDE.zeroExtendedLift H f =
        ActualPDE.zeroExtendedLift H χ * ActualPDE.zeroExtendedLift H u := by
      funext w
      by_cases hw : 0 < w.im
      · simp only [f,ActualPDE.zeroExtendedLift,dif_pos hw,Pi.mul_apply]
      · simp only [ActualPDE.zeroExtendedLift,dif_neg hw,Pi.mul_apply,mul_zero]
    have hfS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H f) ActualPDE.upperHalfPlaneSet := by
      rw [hfLift]
      exact hχ.mul hu.1
    have hfC := actual_complex_surface_continuous H f (hfS.of_le (by simp))
    have hf : ActualPDE.IsSmoothSquareIntegrable H f := ⟨hfS,hfC.memLp_of_hasCompactSupport hfK⟩
    obtain ⟨g,_,_,hg,hΔg⟩ := exists_actual_compact_laplacian H f hfS hfK
    have hk : MemLp k 2 μ := (memLp_congr_ae (hSRaw v hv)).mp (Lp.memLp (S (hv.toLp v)))
    have hSf : hf.2.toLp f = S p.val.1 := by
      apply Lp.ext
      rw [← hU]
      exact hf.2.coeFn_toLp.trans (hSRaw u hu.2).symm
    have hSk : hk.toLp k = S p.val.2 := by
      apply Lp.ext
      rw [← hV₀]
      exact hk.coeFn_toLp.trans (hSRaw v hv).symm
    have hPair : (hf.2.toLp f,hg.toLp g) ∈ A.graph := by
      rw [laplacian_graph]
      apply subset_closure
      exact Submodule.subset_span ⟨f,g,hf,hg,hfK,hΔg,rfl,rfl⟩
    obtain ⟨q,hq,hqLap⟩ := A.mem_graph_iff.mp (compactGraph_le_laplacian_graph H gH p.property)
    let j := p.val.2 - (-1 : ℂ) • p.val.1
    have hRef : R₀ j = p.val.1 := by
      change R₀ (p.val.2-(-1 : ℂ) • p.val.1) = p.val.1
      rw [← hq,← hqLap]
      exact hL₀ q
    obtain ⟨hDom,hLine⟩ := hJGraph j
    have hARef : A ⟨R₀ j,(hR₀ j).choose⟩ = p.val.2 := by
      have he : (⟨R₀ j,(hR₀ j).choose⟩ : A.domain) = q := Subtype.ext (hRef.trans hq.symm)
      rw [he,hqLap]
    have hEval : hg.toLp g = S p.val.2 + J j := by
      obtain ⟨a,ha,ha'⟩ := A.mem_graph_iff.mp hPair
      have haRef : (⟨S (R₀ j),hDom⟩ : A.domain) = a :=
        Subtype.ext ((congrArg S hRef).trans ((ha.trans hSf).symm))
      rw [hARef,haRef] at hLine
      exact ha'.symm.trans hLine
    have hNorm : ‖hg.toLp g - hk.toLp k‖ ≤ Q * ‖j‖ := by
      rw [hEval,hSk,add_comm,add_sub_cancel_right]
      exact (J.le_opNorm j).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    obtain ⟨hf',hg',_,_,hGraph,_⟩ := actual_isometric_raw_transport H G hC E hLocal
      f g hf hfK hSuppF hΔg
    obtain ⟨htU,hAdjU⟩ := measured_end_cutoff_adjoint_readout μ ν B C hB hC E hMP
      (SubgroupLoops.inclusion H G hHG) hE χ hχC.measurable M hχBound hOff T hT u hu.2
    obtain ⟨htV,hAdjV⟩ := measured_end_cutoff_adjoint_readout μ ν B C hB hC E hMP
      (SubgroupLoops.inclusion H G hHG) hE χ hχC.measurable M hχBound hOff T hT v hv
    let F := transport E (fun x : B => f x.val)
    let G' := transport E (fun x : B => g x.val)
    let K := transport E (fun x : B => k x.val)
    have hAdjF : T.adjoint p.val.1 = hf'.2.toLp F := by
      apply Lp.ext
      rw [← hU,hAdjU]
      exact htU.coeFn_toLp.trans (by simpa only [hχReal,f,F] using hf'.2.coeFn_toLp.symm)
    have hK : MemLp K 2 ν := by
      simpa only [hχReal,k,K] using htV
    have hAdjK : T.adjoint p.val.2 = hK.toLp K := by
      apply Lp.ext
      rw [← hV₀,hAdjV]
      exact htV.coeFn_toLp.trans (by simpa only [hχReal,k,K] using hK.coeFn_toLp.symm)
    have hPair' : (hf'.2.toLp F,hg'.toLp G') ∈ A'.graph := by
      rw [laplacian_graph]
      exact hGraph
    obtain ⟨a,ha,ha'⟩ := A'.mem_graph_iff.mp hPair'
    have haT : a.val = T.adjoint p.val.1 := ha.trans hAdjF.symm
    let haDom : T.adjoint p.val.1 ∈ A'.domain := haT ▸ a.property
    have haSame : (⟨T.adjoint p.val.1,haDom⟩ : A'.domain) = a := Subtype.ext haT.symm
    refine ⟨haDom,?_⟩
    rw [haSame,ha',hAdjK]
    change ‖hg'.toLp G' - hK.toLp K‖ ≤ _
    have hDefOff (x : ActualPDE.Surface H) (hx : x ∉ B) : g x-k x = 0 := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H x
      have hz : OrbitSurface.projection H z ∉ tsupport f := fun h => hx (hSuppF h)
      have hg₀ := positive_expression_off_support H f z hz
      rw [hΔg] at hg₀
      simp only [hg₀,k,hOff _ hx,zero_mul,sub_zero]
    rw [supported_end_transport_sub_norm μ ν B C hB hC E hMP g k hg hk hDefOff hg' hK]
    exact hNorm
  obtain ⟨D₀,hD₀,_,hGraph⟩ :=
    exists_reference_cutoff_defect_of_compact_graph_bound A A' (compactCoreGraph H) hCore
      (laplacian_isClosed G gG) (-1) R₀ T.adjoint hR₀ Q (Real.sqrt_nonneg _) hTest
  exact ⟨D₀,hD₀,hGraph⟩

end WP.V5.Spectral.SchulzeExact
