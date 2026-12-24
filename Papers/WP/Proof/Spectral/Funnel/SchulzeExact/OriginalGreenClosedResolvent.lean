import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenSphericalPairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventBridge
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeSpectrum

/-! Identify the exact actual closed-graph shifted inverse with the
Green transform built from the actual spherical averages. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups InnerProductSpace ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving WP.V5.AmbientSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.OperatorFormCore

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "rArea" => (volume.restrict (Ioi (0 : ℝ)))
local notation "A" => originalNativeAngularMean Γ l
local notation "S" => originalNativeSphericalAverage Γ l
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

private theorem original_angular_mean_add_const_mul (u v : Q → ℂ)
    (hu : Continuous u) (hv : Continuous v)
    (B C : ℝ) (hB : ∀ q, ‖u q‖ ≤ B) (hC : ∀ q, ‖v q‖ ≤ C)
    (c : ℂ) (r : ℝ) (z : ℍ) :
    A r (fun q => v q + c * u q) (π z) = A r v (π z) + c * A r u (π z) := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  let W (θ : ℝ) := π (modelFrame (z, θ) • WP.Geometry.HyperbolicModel.Axial.axis r)
  have hW : Continuous W :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group).comp
      ((continuous_modelFrame.comp (continuous_const.prodMk continuous_id)).smul continuous_const)
  have hU : Integrable (fun θ => u (W θ)) rotationAngleLaw :=
    (integrable_const B).mono' (hu.comp hW).aestronglyMeasurable (ae_of_all _ (fun θ => hB _))
  have hV : Integrable (fun θ => v (W θ)) rotationAngleLaw :=
    (integrable_const C).mono' (hv.comp hW).aestronglyMeasurable (ae_of_all _ (fun θ => hC _))
  simp only [originalNativeAngularMean_projection]
  change (∫ θ, v (W θ) + c * u (W θ) ∂rotationAngleLaw) =
    (∫ θ, v (W θ) ∂rotationAngleLaw) + c * (∫ θ, u (W θ) ∂rotationAngleLaw)
  rw [integral_add hV (hU.const_mul c),integral_const_mul]

set_option maxHeartbeats 500000 in
/-- On the original compact smooth graph the Green transform is a left
inverse of the positive shifted differential expression. -/
theorem original_green_spherical_operator_on_compact_graph (s : ℝ) (hs : 1 < s)
    (p : H × H) (hp : p ∈ ActualOperator.compactCoreGraph l.group) :
    originalGreenSphericalOperator Γ l s hs (p.2 + ((s : ℂ) * ((s : ℂ) - 1)) • p.1) = p.1 := by
  let P := ActualOperator.compactCoreGraph l.group
  let D := P.map (LinearMap.fst ℂ H H)
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let G := originalGreenSphericalOperator Γ l s hs
  obtain ⟨u,v,hu,hV,hcu,hLap,huEq,hvEq⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group p).mp hp
  have hUCont := continuous_of_native_smooth Γ l u hu.1
  obtain ⟨v',hv'Cont,hcv',_,hLap'⟩ := exists_actual_compact_laplacian l.group u hu.1 hcu
  have hvEq' : v' = v := by
    funext q
    obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
    exact (hLap' z).symm.trans (hLap z)
  rw [hvEq'] at hv'Cont hcv'
  obtain ⟨M,hM⟩ := bounded_of_continuous_compact Γ l u hUCont hcu
  obtain ⟨N,hN⟩ := bounded_of_continuous_compact Γ l v hv'Cont hcv'
  let f (q : Q) := v q + c * u q
  have hF : MemLp f 2 qArea := hV.add (hu.2.const_smul c)
  have hFCont : Continuous f := hv'Cont.add (continuous_const.mul hUCont)
  have hCProduct : HasCompactSupport ((fun _ : Q => c) • u) := hcu.smul_left
  have hFCompact : HasCompactSupport f := hcv'.add hCProduct
  obtain ⟨B,hB⟩ := bounded_of_continuous_compact Γ l f hFCont hFCompact
  have hFtoLp : hF.toLp f = p.2 + c • p.1 := calc
    _ = hV.toLp v + c • hu.2.toLp u :=
      (hV.toLp_add (hu.2.const_smul c)).trans
        (congrArg (fun w : H => hV.toLp v + w) (MemLp.toLp_const_smul c hu.2))
    _ = _ := by rw [huEq,hvEq]
  have hRow (q : Q) : (∫ r, freeHyperbolicGreenWeight s r • A r f q ∂rArea) = u q := by
    obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
    have hA (r : ℝ) : A r f (π z) = A r v (π z) + c * A r u (π z) :=
      original_angular_mean_add_const_mul Γ l u v hUCont hv'Cont M N hM hN c r z
    simp_rw [hA,smul_eq_mul]
    exact original_angular_green_inverse Γ l s hs u v hu.1 hv'Cont hLap M N hM hN z
  let x := G (p.2 + c • p.1) - p.1
  have hOrth (y : H) (hy : y ∈ D) : inner ℂ y x = 0 := by
    obtain ⟨p',hp',hyEq⟩ := Submodule.mem_map.mp hy
    change p'.1 = y at hyEq
    obtain ⟨g,_,hg,_,hcg,_,hgEq,_⟩ :=
      (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group p').mp hp'
    have hgCont := continuous_of_native_smooth Γ l g hg.1
    have hPair := original_green_spherical_operator_inner Γ l s hs f g hFCont hgCont hFCompact hcg
      hF hg.2 B hB
    simp_rw [hRow] at hPair
    have hInner : inner ℂ (hg.2.toLp g) (hu.2.toLp u) =
        ∫ q, inner ℂ (g q) (u q) ∂qArea := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.2.coeFn_toLp,hu.2.coeFn_toLp] with q hq huq
      exact congrArg₂ (inner ℂ) hq huq
    rw [← hInner,hFtoLp,huEq,hgEq,hyEq] at hPair
    change inner ℂ y (G (p.2 + c • p.1)) = inner ℂ y p.1 at hPair
    simp only [x,inner_sub_right,hPair,sub_self]
  have hDense : Dense (D : Set H) := ActualOperator.compactCoreGraph_dense l.group
  have hClosed : IsClosed {y : H | inner ℂ y x = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hXX : inner ℂ x x = 0 := closure_minimal (fun _ hy => hOrth _ hy) hClosed (hDense x)
  have hx : x = 0 := inner_self_eq_zero.mp hXX
  exact sub_eq_zero.mp hx

set_option maxHeartbeats 450000 in
/-- The explicit free Green transform gives the true negative resolvent
on the original quotient. The hypotheses identify the given resolvent
as the two-sided inverse of the original closed graph at this shift. -/
theorem original_green_spherical_operator_eq_resolvent (s : ℝ) (hs : 1 < s)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (R : H →L[ℂ] H)
    (hRight : ∀ f : H, ∃ h : R f ∈ (ActualOperator.laplacian l.group hG).domain,
      ActualOperator.laplacian l.group hG ⟨R f,h⟩ + ((s : ℂ) * ((s : ℂ) - 1)) • R f = f)
    (hLeft : ∀ u : (ActualOperator.laplacian l.group hG).domain,
      R (ActualOperator.laplacian l.group hG u +
        ((s : ℂ) * ((s : ℂ) - 1)) • (u : H)) = (u : H)) :
    originalGreenSphericalOperator Γ l s hs = R := by
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let E (p : H × H) := p.2 + c • p.1
  let L := ActualOperator.laplacian l.group hG
  let G := originalGreenSphericalOperator Γ l s hs
  have hApprox (f : H) (ε : ℝ) (hε : 0 < ε) :
      ∃ p ∈ ActualOperator.compactCoreGraph l.group, ‖E p - f‖ < ε := by
    have hR (f : H) : ∃ h : R f ∈ L.domain, L ⟨R f,h⟩ - (-c) • R f = f := by
      obtain ⟨h,hf⟩ := hRight f
      exact ⟨h,by simpa only [neg_smul,sub_neg_eq_add] using hf⟩
    obtain ⟨p,hp,_,hY⟩ := actual_resolvent_compact_graph_approximation l.group hG (-c) R hR f ε hε
    exact ⟨p,hp,by simpa only [E,neg_smul,sub_neg_eq_add] using hY⟩
  have hD : Dense (E '' (ActualOperator.compactCoreGraph l.group : Set (H × H))) := by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p,hp,hY⟩ := hApprox f ε hε
    refine ⟨E p, ⟨p,hp,rfl⟩,?_⟩
    rw [dist_eq_norm,norm_sub_rev]
    exact hY
  have hEq : Set.EqOn G R (E '' (ActualOperator.compactCoreGraph l.group : Set (H × H))) := by
    rintro _ ⟨p,hp,rfl⟩
    have hGraph := ActualOperator.compactGraph_le_laplacian_graph l.group hG hp
    obtain ⟨x,hFirst,hSecond⟩ := L.mem_graph_iff.mp hGraph
    have hR : R (E p) = p.1 := by
      change R (p.2 + c • p.1) = p.1
      rw [← hFirst,← hSecond,hLeft]
    exact (original_green_spherical_operator_on_compact_graph Γ l s hs p hp).trans hR.symm
  have hClosed : IsClosed {f : H | G f = R f} := isClosed_eq G.continuous R.continuous
  apply ContinuousLinearMap.ext
  intro f
  exact closure_minimal (fun _ hf => hEq hf) hClosed (hD f)

/-- The Green transform itself is the two-sided real negative inverse
of the original closed hyperbolic Laplacian. -/
theorem original_green_spherical_operator_actual_resolvent (s : ℝ) (hs : 1 < s)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)) :
    let L := ActualOperator.laplacian l.group hG
    let G := originalGreenSphericalOperator Γ l s hs
    let c := (s : ℂ) * ((s : ℂ) - 1)
    (∀ f : H, ∃ h : G f ∈ L.domain, L ⟨G f,h⟩ + c • G f = f) ∧
    (∀ u : L.domain, G (L u + c • (u : H)) = (u : H)) := by
  let L := ActualOperator.laplacian l.group hG
  have hNonneg := nonnegative_selfAdjoint_realSpectrum_subset L
    (ActualOperator.laplacian_selfAdjoint l.group hG) (ActualOperator.laplacian_isClosed l.group hG)
    (ActualOperator.laplacian_nonnegative l.group hG)
  have hNeg : -(s * (s - 1)) < 0 :=
    neg_lt_zero.mpr (mul_pos (zero_lt_one.trans hs) (sub_pos.mpr hs))
  have hNot : -(s * (s - 1)) ∉ realSpectrum L :=
    fun h => hNeg.not_ge (hNonneg h)
  have hR : IsResolventAt L ((-(s * (s - 1)) : ℝ) : ℂ) := not_not.mp hNot
  obtain ⟨R,hRight,hLeft⟩ := hR
  have hR' (f : H) : ∃ h : R f ∈ L.domain, L ⟨R f,h⟩ + ((s : ℂ) * ((s : ℂ) - 1)) • R f = f := by
    obtain ⟨h,hf⟩ := hRight f
    exact ⟨h,by simpa only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,neg_smul,sub_neg_eq_add] using hf⟩
  have hL' (u : L.domain) :
      R (L u + ((s : ℂ) * ((s : ℂ) - 1)) • (u : H)) = (u : H) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,neg_smul,sub_neg_eq_add] using hLeft u
  dsimp only
  rw [original_green_spherical_operator_eq_resolvent Γ l s hs hG R hR' hL']
  exact ⟨hR',hL'⟩

end WP.V5.Spectral.SchulzeExact
