import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSeparatedEndCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NestedEndCutoffSupport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SeparatedBoundedReferenceCutoff
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts

/-! On an actual original embedded cyclic end, the two nested smooth
cutoffs give the exact relative resolvent on the complete model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.CriticalTrials WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

set_option maxHeartbeats 900000 in
/-- The original surface and its embedded complete elementary end have
the exact separated comparison on their genuine closed resolvents. -/
theorem actual_nested_end_relative_resolvent
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ κ θ : ActualPDE.Surface H → ℂ) (M : ℝ≥0)
    (hκ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H κ) ActualPDE.upperHalfPlaneSet)
    (hκReal : ∀ x, star (κ x) = κ x)
    (hκBound : ∀ x ∈ OrbitSurface.projection H '' V, ‖κ x‖ ≤ M)
    (hκSupp : tsupport κ ⊆ OrbitSurface.projection H '' V)
    (hχOff : ∀ x ∉ OrbitSurface.projection H '' V, χ x = 0)
    (hχOne : ∀ x ∈ tsupport κ, χ x = 1)
    (hθOne : ∀ x, χ x * (star (κ x) * θ x) = θ x)
    (T U D : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (C : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space G)
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ u : ActualPDE.L2Space G, T u =ᵐ[ActualPDE.surfaceArea H]
      fun x => χ x * u (SubgroupLoops.inclusion H G hHG x))
    (hU : ∀ u : ActualPDE.L2Space G, U u =ᵐ[ActualPDE.surfaceArea H]
      fun x => κ x * u (SubgroupLoops.inclusion H G hHG x))
    (hJ : ∀ v : ActualPDE.L2Space H, J v =ᵐ[ActualPDE.surfaceArea H] fun x => θ x * v x)
    (hG₀ : IsResolventAt (laplacian G gG) (-1))
    (hH₀ : IsResolventAt (laplacian H gH) (-1))
    (hT₀ : let A := laplacian G gG
      let B := laplacian H gH
      let R₀ := partialResolvent A (-1)
      ∀ f : ActualPDE.L2Space G, ∃ h : T (R₀ f) ∈ B.domain,
        B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(partialResolvent_right A (-1) hG₀ f).choose⟩) + D f)
    (hU₀ : let A := laplacian G gG
      let B := laplacian H gH
      let S₀ := partialResolvent B (-1)
      ∀ f : ActualPDE.L2Space H, ∃ h : U.adjoint (S₀ f) ∈ A.domain,
        A ⟨U.adjoint (S₀ f),h⟩ =
          U.adjoint (B ⟨S₀ f,(partialResolvent_right B (-1) hH₀ f).choose⟩) + C f)
    (β : ℂ) (hGβ : IsResolventAt (laplacian G gG) β) (hHβ : IsResolventAt (laplacian H gH) β) :
    let R := partialResolvent (laplacian G gG) β
    let S := partialResolvent (laplacian H gH) β
    let L := ContinuousLinearMap.id ℂ (ActualPDE.L2Space G) + (β+1) • R
    let N := ContinuousLinearMap.id ℂ (ActualPDE.L2Space H) + (β+1) • S
    J.comp (T.comp (R.comp (U.adjoint.comp J))) - J.comp (S.comp J) =
      -(J.comp (S.comp (D.comp (L.comp (C.comp (N.comp J)))))) := by
  dsimp only
  let A := laplacian G gG
  let B := laplacian H gH
  let R₀ := partialResolvent A (-1)
  let S₀ := partialResolvent B (-1)
  let R := partialResolvent A β
  let S := partialResolvent B β
  let μ := ActualPDE.surfaceArea H
  let ν := ActualPDE.surfaceArea G
  let X := OrbitSurface.projection H '' V
  let Y := OrbitSurface.projection G '' V
  let e := SubgroupLoops.inclusion H G hHG
  have hX : IsOpen X := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _ hOpen
  have hY : IsOpen Y := (OrbitSurface.isOpenQuotientMap_projection G).isOpenMap _ hOpen
  obtain ⟨E,hE,hMP,_,_⟩ := exists_original_end_bilateral_transport H G hHG V hOpen hV hLift
  have he := end_inclusion_measurePreserving H G hHG V hOpen hV hLift
  have hQ : Measure.QuasiMeasurePreserving e (μ.restrict X) ν :=
    he.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hκOff (x : ActualPDE.Surface H) (hx : x ∉ X) : κ x = 0 := by
    by_contra hn
    exact hx (hκSupp (subset_tsupport κ hn))
  have hκMeas := (actual_complex_surface_continuous H κ (hκ.of_le (by simp))).measurable
  have hGlue : ∀ v, T (U.adjoint (J v)) = J v :=
    measured_nested_end_cutoff_glue μ ν X Y hX hY E hMP e hE hQ χ κ θ hκMeas M hκBound
      hχOff hκOff T U J hT hU hJ hθOne
  let hR₀ := partialResolvent_right A (-1) hG₀
  let hS₀ := partialResolvent_right B (-1) hH₀
  let hRLeft₀ := partialResolvent_left A (-1) hG₀
  let hSLeft₀ := partialResolvent_left B (-1) hH₀
  have hTD := cutoff_closed_domain_commutator_from_reference A B (-1) R₀ T D hR₀ hRLeft₀ hT₀
  have hUC := cutoff_closed_domain_commutator_from_reference B A (-1) S₀ U.adjoint C hS₀ hSLeft₀ hU₀
  have hCore : (B.graph : Set (ActualPDE.L2Space H × ActualPDE.L2Space H)) =
      closure (compactCoreGraph H : Set (ActualPDE.L2Space H × ActualPDE.L2Space H)) := by
    rw [laplacian_graph]
    rfl
  have hTests (p : ActualPDE.L2Space H × ActualPDE.L2Space H) (hp : p ∈ compactCoreGraph H) :
      ∃ q ∈ A.graph, q.1 = U.adjoint p.1 ∧ (T q.1,T q.2) ∈ B.graph := by
    obtain ⟨q,hq,hTq⟩ := actual_separated_end_cutoff_compact_graph H G hHG V hOpen hV hLift χ κ M
      hκ hκReal hκBound hκSupp hχOff hχOne T U hT hU ⟨p,hp⟩
    exact ⟨q.val,compactGraph_le_laplacian_graph G gG q.property,hq,
      compactGraph_le_laplacian_graph H gH hTq⟩
  have hSep := nested_end_cutoff_support_of_compact_pairs A B (compactCoreGraph H) hCore (-1)
    T D U.adjoint C hTD hUC hTests
  have hOff (v : B.domain) :
      D (U.adjoint (B v) + C (B v - (-1 : ℂ) • (v : ActualPDE.L2Space H)) -
        (-1 : ℂ) • U.adjoint (v : ActualPDE.L2Space H)) = 0 := by
    simpa only [(hUC v).choose_spec] using hSep v
  simpa only [sub_neg_eq_add] using separated_relative_resolvent_from_bounded_reference
    A B (-1) β R₀ R S₀ S J T D U.adjoint C hR₀ hRLeft₀ hS₀ hSLeft₀
    (partialResolvent_right A β hGβ) (partialResolvent_left A β hGβ)
    (partialResolvent_right B β hHβ) (partialResolvent_left B β hHβ) hT₀ hU₀ hOff hGlue

end WP.V5.Spectral.SchulzeExact
