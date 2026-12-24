import Papers.WP.Proof.Spectral.PattersonSullivan.OrbitalResolventComparison
import Papers.WP.Proof.Spectral.PattersonSullivan.UniversalQuarterUpper

/-! The upper branch of the original Patterson–Sullivan comparison.
A positivity-preserving resolvent on the original operator forces
convergence of the literal lifted Poincaré series. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology Laplacian ContDiff

namespace WP.V5.Spectral.PattersonSullivan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.HeckePoincareProof
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving

def PositiveQuotientResolventSolvable (G : Subgroup SL(2,ℝ)) (lam : ℝ) : Prop :=
  ∀ F : OrbitSurface G → ℝ, Continuous F → HasCompactSupport F → (∀ x, 0 ≤ F x) →
    ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun x => (F x : ℂ)))
      ActualPDE.upperHalfPlaneSet →
    ∃ Y : OrbitSurface G → ℝ, (∀ x, 0 ≤ Y x) ∧
      ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift G (fun x => (Y x : ℂ)))
        ActualPDE.upperHalfPlaneSet ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression G (fun x => (Y x : ℂ)) z =
        ((lam*Y (OrbitSurface.projection G z) + F (OrbitSurface.projection G z) : ℝ) : ℂ)

private theorem liftPoincareConverges_of_positiveResolvent (G : Subgroup SL(2,ℝ))
    [DiscreteTopology G] {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s*(1-s) < t*(1-t)) (hR : PositiveQuotientResolventSolvable G (t*(1-t))) :
    liftPoincareConverges G s := by
  let lam := t*(1-t)
  obtain ⟨F,hF,hFcompact,hF₀,hFS,hFD⟩ := exists_radial_resolvent_forcing G (ht.le.trans hts.le) hs
  obtain ⟨Y,hY₀,hYS,hYPDE⟩ := hR F hF hFcompact hF₀ hFS
  let YLift := ActualPDE.zeroExtendedLift G (fun q => (Y q : ℂ))
  let U := Complex.reCLM ∘ YLift
  have hU : ContDiffOn ℝ 2 U ActualPDE.upperHalfPlaneSet :=
    Complex.reCLM.contDiff.comp_contDiffOn hYS
  have hRead (z : ℍ) : U (z : ℂ) = Y (OrbitSurface.projection G z) := by
    simp [U,YLift,ActualPDE.zeroExtendedLift,z.im_pos]
  apply liftPoincareConverges_of_shiftedPlaneLaplacian ht hts U hU
    (fun z => by rw [hRead]; exact hY₀ _)
  intro S z
  have hOpen : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hD : ContDiffAt ℝ 2 YLift (z : ℂ) := hYS.contDiffAt (hOpen.mem_nhds z.im_pos)
  have hEq : shiftedPlaneLaplacian lam U z = F (OrbitSurface.projection G z) := by
    unfold shiftedPlaneLaplacian
    rw [hRead]
    have h := congrArg Complex.re (hYPDE z)
    change (-((z.im^2:ℝ):ℂ)*Δ YLift (z : ℂ)).re =
      ((lam*Y (OrbitSurface.projection G z)+F (OrbitSurface.projection G z):ℝ):ℂ).re at h
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero] at h
    have hLap : Δ U (z : ℂ) = (Δ YLift (z : ℂ)).re := hD.laplacian_CLM_comp_left
    rw [hLap]
    linarith only [h]
  exact (hFD S z).trans_eq hEq.symm

theorem actual_spectralBottom_le_exponentBranch_of_resolvent
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hHalf : (1:ℝ)/2 < surfaceCriticalExponent Γ)
    (hR : ∀ lam : ℝ,
      lam < sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hG)) →
      PositiveQuotientResolventSolvable l.group lam) :
    sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hG)) ≤
      surfaceCriticalExponent Γ * (1 - surfaceCriticalExponent Γ) := by
  let δ := surfaceCriticalExponent Γ
  let B := sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hG))
  by_contra! hcontra
  have hN : ∀ᶠ t : ℝ in 𝓝 δ, t*(1-t) < B :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).continuousAt (x := δ)).eventually
      (gt_mem_nhds hcontra)
  obtain ⟨r,hr,hNear⟩ := Metric.eventually_nhds_iff.mp hN
  obtain ⟨t,ht,htδ⟩ := exists_between (max_lt_iff.mpr (show (1:ℝ)/2 < δ ∧ δ-r < δ from
    ⟨hHalf, by linarith⟩))
  have htHalf : (1:ℝ)/2 < t := (le_max_left _ _).trans_lt ht
  have htNear : t ∈ ball δ r := by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr htδ),neg_sub]
    linarith only [(le_max_right ((1:ℝ)/2) (δ-r)).trans_lt ht]
  have htB : t*(1-t) < B := hNear htNear
  obtain ⟨s,hts,hsδ⟩ := exists_between htδ
  have hs : s*(1-s) < t*(1-t) := by
    nlinarith only [mul_pos (sub_pos.mpr hts) (show 0 < s+t-1 by linarith)]
  have hConv := liftPoincareConverges_of_positiveResolvent l.group (by linarith) hts hs (hR _ htB)
  have hδ : δ ≤ s := by
    change surfaceCriticalExponent Γ ≤ s
    rw [surfaceCriticalExponent_eq_lift Γ l]
    exact csInf_le ⟨0,fun _ h => h.1⟩ (show s ∈ _ from ⟨by linarith,hConv⟩)
  exact hsδ.not_ge hδ

theorem actual_spectralBottom_le_original_branch_of_resolvent
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hR : ∀ lam : ℝ,
      lam < sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hG)) →
      PositiveQuotientResolventSolvable l.group lam) :
    sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hG)) ≤
      if surfaceCriticalExponent Γ ≤ 1/2 then (1/4 : ℝ)
      else surfaceCriticalExponent Γ*(1-surfaceCriticalExponent Γ) := by
  split_ifs with h
  · exact actual_spectralBottom_le_quarter l.group hG
  · exact actual_spectralBottom_le_exponentBranch_of_resolvent Γ l hG (lt_of_not_ge h) hR

#print axioms actual_spectralBottom_le_exponentBranch_of_resolvent
#print axioms actual_spectralBottom_le_original_branch_of_resolvent

end WP.V5.Spectral.PattersonSullivan
