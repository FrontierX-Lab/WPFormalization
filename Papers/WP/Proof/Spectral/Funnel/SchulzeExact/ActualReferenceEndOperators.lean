import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndClosedCutoffSupport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndCutoffDerivativeBounds
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedEndResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndCutoffAdjoint
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SeparatedEndCompactKernelFactor

/-! The two original end commutators and the physical observer are built
on the same actual cyclic quotient and the same embedded open end. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

private theorem exists_real_actual_end_observer (H : Subgroup SL(2, ℝ)) [DiscreteTopology H]
    [IsCancelSMul H ℍ] (θ : ActualPDE.Surface H → ℝ) (hθ : Measurable θ)
    (hBound : ∀ x, |θ x| ≤ 1) :
    ∃ J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H,
      J.adjoint = J ∧ ‖J‖ ≤ 1 ∧ ∀ u : ActualPDE.L2Space H,
      J u =ᵐ[ActualPDE.surfaceArea H] fun x => (θ x : ℂ) * u x := by
  let μ := ActualPDE.surfaceArea H
  have hMP : MeasurePreserving id (μ.restrict univ) (μ.restrict univ) :=
    MeasurePreserving.id _
  obtain ⟨J,hJ,hRead⟩ := exists_measured_region_cutoff_operator μ μ univ univ
    MeasurableSet.univ id hMP (fun x => (θ x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hθ) 1
    (by simp) (by intro x _; simpa using hBound x)
  refine ⟨J,?_,by simpa using hJ,fun u => hRead u⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hRead u,hRead v] with x hu hv
  rw [hu,hv,id_eq]
  change inner ℂ ((θ x : ℂ) • v x) (u x) = inner ℂ (v x) ((θ x : ℂ) • u x)
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

/-- Multiplication by a bounded real actual quotient function is the
same self-adjoint observer on its original Hilbert space. -/
theorem exists_actual_real_surface_multiplier (H : Subgroup SL(2, ℝ))
    [DiscreteTopology H] [IsCancelSMul H ℍ] (θ : ActualPDE.Surface H → ℝ)
    (hθ : Measurable θ) (hBound : ∀ x, |θ x| ≤ 1) :
    ∃ J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H,
      J.adjoint = J ∧ ‖J‖ ≤ 1 ∧ ∀ u : ActualPDE.L2Space H,
      J u =ᵐ[ActualPDE.surfaceArea H] fun x => (θ x : ℂ) * u x :=
  exists_real_actual_end_observer H θ hθ hBound

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- Data of one real smooth cutoff on a genuine original end, where
only its transition has compact support. -/
structure ActualEndReferenceCutoff (V : Set ℍ) (χ : ActualPDE.Surface H → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H (fun q => (χ q : ℂ)))
    ActualPDE.upperHalfPlaneSet
  bounded : ∀ q, |χ q| ≤ 1
  supportInside : tsupport (fun q => (χ q : ℂ)) ⊆ OrbitSurface.projection H '' V
  closedOriginalSupport : Topology.IsClosedEmbedding (fun q : tsupport (fun q => (χ q : ℂ)) =>
    SubgroupLoops.inclusion H G hHG q.val)
  transition : ∃ K : Set (ActualPDE.Surface H), IsCompact K ∧
    ∀ q ∉ K, ∃ a : ℝ, χ =ᶠ[𝓝 q] fun _ => a

private def actualEndNegativeGraph
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (hG₀ : IsResolventAt (laplacian G gG) (-1))
    (T D : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H) : Prop :=
  let A := laplacian G gG
  let B := laplacian H gH
  let R := partialResolvent A (-1)
  ∀ f : ActualPDE.L2Space G, ∃ h : T (R f) ∈ B.domain,
    B ⟨T (R f),h⟩ = T (A ⟨R f,(partialResolvent_right A (-1) hG₀ f).choose⟩) + D f

set_option maxHeartbeats 1500000 in
/-- The exact nested reference comparison has both original forward
compact graph defects, the physical reverse defect and one self-adjoint
observer. All four operators are chosen at the same reference inverse. -/
theorem exists_actual_nested_end_reference_operators
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (hG₀ : IsResolventAt (laplacian G gG) (-1))
    (hH₀ : IsResolventAt (laplacian H gH) (-1))
    (V : Set ℍ) (hO : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ κ θ : ActualPDE.Surface H → ℝ)
    (hχ : ActualEndReferenceCutoff H G hHG V χ) (hκ : ActualEndReferenceCutoff H G hHG V κ)
    (hθ : Measurable θ) (hθBound : ∀ x, |θ x| ≤ 1)
    (hχOne : ∀ x ∈ tsupport (fun q => (κ q : ℂ)), χ x = 1)
    (hθOne : ∀ x, χ x * (κ x * θ x) = θ x) :
    ∃ T U D D' : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H,
      ∃ C : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space G,
      ∃ J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H,
      let e := SubgroupLoops.inclusion H G hHG
      let A := laplacian G gG
      let B := laplacian H gH
      let R₀ := partialResolvent A (-1)
      let S₀ := partialResolvent B (-1)
      J.adjoint = J ∧
      (∀ v : ActualPDE.L2Space H, J v =ᵐ[ActualPDE.surfaceArea H] fun x => (θ x : ℂ)*v x) ∧
      (∀ v : ActualPDE.L2Space G, T v =ᵐ[ActualPDE.surfaceArea H] fun x => (χ x : ℂ)*v (e x)) ∧
      (∀ v : ActualPDE.L2Space G, U v =ᵐ[ActualPDE.surfaceArea H] fun x => (κ x : ℂ)*v (e x)) ∧
      actualEndNegativeGraph H G gG gH hG₀ T D ∧ actualEndNegativeGraph H G gG gH hG₀ U D' ∧
      R₀.comp C = -(S₀.adjoint.comp D').adjoint ∧
      ∀ β : ℂ, IsResolventAt A β → IsResolventAt B β →
        let R := partialResolvent A β
        let S := partialResolvent B β
        let L := ContinuousLinearMap.id ℂ (ActualPDE.L2Space G) + (β+1) • R
        let N := ContinuousLinearMap.id ℂ (ActualPDE.L2Space H) + (β+1) • S
        J.comp (T.comp (R.comp (U.adjoint.comp J))) - J.comp (S.comp J) =
          -(J.comp (S.comp (D.comp (L.comp (C.comp (N.comp J)))))) := by
  dsimp only
  let A := laplacian G gG
  let B := laplacian H gH
  let R₀ := partialResolvent A (-1)
  let S₀ := partialResolvent B (-1)
  have hForward (φ : ActualPDE.Surface H → ℝ)
      (hφ : ActualEndReferenceCutoff H G hHG V φ) :
      ∃ T Q : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H,
        (∀ u : ActualPDE.L2Space G, T u =ᵐ[ActualPDE.surfaceArea H]
          fun x => (φ x : ℂ) * u (SubgroupLoops.inclusion H G hHG x)) ∧
        actualEndNegativeGraph H G gG gH hG₀ T Q := by
    obtain ⟨K,hK,hLoc⟩ := hφ.transition
    obtain ⟨L,D,hL,hD,hLap,hX,hY⟩ := actual_end_cutoff_derivative_bounds H φ hφ.smooth K hK hLoc
    obtain ⟨T,Q,_,_,hT,hQ⟩ := exists_actual_reference_end_cutoff_defect H G hHG gG gH V hO hV hLift
      (fun q => (φ q : ℂ)) 1 L D hL hD hφ.smooth
      (fun q _ => by simpa using hφ.bounded q)
      (tsupport (fun q => (φ q : ℂ))) subset_rfl hφ.supportInside hφ.closedOriginalSupport
      hLap hX hY R₀ (partialResolvent_right A (-1) hG₀)
    exact ⟨T,Q,hT,hQ⟩
  obtain ⟨T,D,hT,hD⟩ := hForward χ hχ
  obtain ⟨U,D',hU,hD'⟩ := hForward κ hκ
  obtain ⟨K,hK,hLoc⟩ := hκ.transition
  obtain ⟨L,M,hL,hM,hLap,hX,hY⟩ := actual_end_cutoff_derivative_bounds H κ hκ.smooth K hK hLoc
  obtain ⟨C,_,hC⟩ := exists_actual_reference_end_cutoff_adjoint_defect H G hHG gH gG
    V hO hV hLift (fun q => (κ q : ℂ)) 1 L M hL hM hκ.smooth
    (fun q => Complex.conj_ofReal _) (fun q _ => by simpa using hκ.bounded q)
    hκ.supportInside hLap hX hY U hU S₀ (partialResolvent_right B (-1) hH₀)
    (partialResolvent_left B (-1) hH₀)
  obtain ⟨J,hJ,_,hJRead⟩ := exists_real_actual_end_observer H θ hθ hθBound
  have hAdj : R₀.comp C = -(S₀.adjoint.comp D').adjoint := by
    have hA : IsSelfAdjoint A := laplacian_selfAdjoint G gG
    have hB : IsSelfAdjoint B := laplacian_selfAdjoint H gH
    have hAs : A.IsFormalAdjoint A := by
      have h := A.adjoint_isFormalAdjoint hA.dense_domain
      rw [LinearPMap.isSelfAdjoint_def] at hA
      rwa [hA] at h
    have hBs : B.IsFormalAdjoint B := by
      have h := B.adjoint_isFormalAdjoint hB.dense_domain
      rw [LinearPMap.isSelfAdjoint_def] at hB
      rwa [hB] at h
    let hR := partialResolvent_right A (-1) hG₀
    let hS := partialResolvent_right B (-1) hH₀
    have hRA : R₀.adjoint = R₀ := formal_adjoint_reference_resolvents A (-1) hAs R₀ R₀
      hR (by simpa using hR)
    exact reference_defect_inverse_adjoint A B (-1) hAs hBs R₀ S₀ hRA hR hS U D' C
      (cutoff_closed_domain_commutator_from_reference A B (-1) R₀ U D' hR
        (partialResolvent_left A (-1) hG₀) hD')
      (cutoff_closed_domain_commutator_from_reference B A (-1) S₀ U.adjoint C hS
        (partialResolvent_left B (-1) hH₀) hC)
  refine ⟨T,U,D,D',C,J,hJ,hJRead,hT,hU,hD,hD',hAdj,?_⟩
  intro β hGβ hHβ
  exact actual_nested_end_relative_resolvent H G hHG gG gH V hO hV hLift
    (fun q => (χ q : ℂ)) (fun q => (κ q : ℂ)) (fun q => (θ q : ℂ)) 1 hκ.smooth
    (fun q => Complex.conj_ofReal _) (fun q _ => by simpa using hκ.bounded q)
    hκ.supportInside (fun q hq => image_eq_zero_of_notMem_tsupport (f := fun x => (χ x : ℂ))
      (fun h => hq (hχ.supportInside h)))
    (fun q hq => by exact_mod_cast hχOne q hq)
    (fun q => by
      rw [show star (κ q : ℂ) = (κ q : ℂ) from Complex.conj_ofReal _]
      exact_mod_cast hθOne q) T U D C J hT hU hJRead hG₀ hH₀ hD hC β hGβ hHβ

end WP.V5.Spectral.SchulzeExact
