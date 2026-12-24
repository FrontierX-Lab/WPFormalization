import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.ActualSignedCoreFamily
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.FullRealGraphPair
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.ActualNoncyclicSignDomain
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualClassicalTargets
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalEffectiveDeck

/-! Otal–Rosas dimension reduction for the full original small point
spectrum, including the constant and all residual modes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.WeakRealForm
open WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum
open WP.V5.Stage1.RegularizedHeat.ResidualClassicalProposal

/-- The actual continuously parametrized full real small eigenspan satisfies
the signed-core dimension inequality on its original native surface. -/
theorem actual_full_small_point_count_of_original_native_lift
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph l.group)) :
    ClassicalActualSmallSpectrumTopologicalTarget l.group hG := by
  intro hf
  let K := l.group
  let Q := ActualPDE.Surface K
  let : IsFiniteMeasure (ActualPDE.surfaceArea K) := ⟨lt_top_iff_ne_top.mpr hf⟩
  let R := fullSmallRealSpace K hG
  let : FiniteDimensional ℝ R := (reLinear (rawWindow K hG (1 / 4))).finiteDimensional_range
  let d := Module.finrank ℝ R
  let N := CompleteFiniteType.negativeEuler K hf
  let b := Module.finBasis ℝ R
  let T := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let v (t : T) : R := ∑ i : Fin d, (t.val i) • b i
  let F (a : T × Q) : ℝ := ∑ i : Fin d, a.1.val i * (b i).val a.2
  have hEval (t : T) (p : Q) : F (t,p) = (v t).val p := by
    simp [F,v,Finset.sum_apply,smul_eq_mul]
  have hContinuous (r : R) : Continuous r.val := by
    obtain ⟨g, hu, hg, _, _⟩ := actual_fullSmallReal_graph_pair K hG r
    have hC := actual_complex_surface_continuous K _ (hu.1.of_le (by simp))
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hC
  have hF : Continuous F := by
    unfold F
    apply continuous_finsetSum _
    intro i _
    have hCoords : Continuous (fun w : EuclideanSpace ℝ (Fin d) => w.ofLp) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)
    have hi : Continuous (fun t : T => t.val i) :=
      ((continuous_apply i).comp hCoords).comp continuous_subtype_val
    exact (hi.comp continuous_fst).mul ((hContinuous (b i)).comp continuous_snd)
  have hOdd (t : T) (p : Q) : F (euclideanUnitSphereAntipode t, p) = -F (t,p) := by
    simp only [F, euclideanUnitSphereAntipode, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hNonzero (t : T) : v t ≠ 0 := by
    intro he
    have hCoord (i : Fin d) : t.val i = 0 := by
      have h := congrArg (fun r : R => b.repr r i) he
      simp [v, b, Finsupp.single_apply] at h
      exact h
    have hZ : t.val = 0 := by
      ext i
      exact hCoord i
    have hnorm : ‖t.val‖ = 1 := by simpa only [T,mem_sphere,dist_zero_right] using t.property
    simp [hZ] at hnorm
  have hSmooth (t : T) (z : ℍ) :
      ContDiffAt ℝ (⊤ : ENat) (realComplexLift K (fun p => F (t,p))) (z : ℂ) := by
    obtain ⟨g, hu, hg, _, _⟩ := actual_fullSmallReal_graph_pair K hG (v t)
    have hz := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
    simp only [hEval]
    exact Complex.reCLM.contDiff.contDiffAt.comp (z : ℂ) (hu.1.contDiffAt hz)
  have hSign (t : T) : Nonempty (PositiveCoreDomain Γ l (fun p => F (t,p))) ∨
      Nonempty (PositiveCoreDomain Γ l (fun p => -F (t,p))) := by
    obtain ⟨g, hu, hg, hDiff, hRay⟩ := actual_fullSmallReal_graph_pair K hG (v t)
    obtain ⟨D,x,hx,hO,hConn,hComp,hBd,hNC,hSign⟩ :=
      actual_strict_quarter_has_noncyclic_smooth_sign_domain K _ g hu hg hDiff
        (fun _ => Complex.ofReal_im _) (hRay (hNonzero t))
    let i : ActualSignCoreDomain Γ l := ⟨D,x,hx,hO,hConn,hComp,hBd,hNC⟩
    rcases hSign with h | h
    · refine Or.inl ⟨⟨i,fun p hp => ?_⟩⟩
      change 0 < F (t,p)
      rw [hEval]
      simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using h hp
    · refine Or.inr ⟨⟨i,fun p hp => ?_⟩⟩
      change 0 < -F (t,p)
      rw [hEval, neg_pos]
      simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using h hp
  have hBound : d ≤ N := actual_signed_core_dimension_bound Γ l
    (CompleteFiniteType.geometric_gauss_bonnet K hf) F hF hOdd hSmooth hSign
  rw [actual_full_small_point_measure_eq_real_finrank K hG]
  exact_mod_cast hBound

/-- Full original point-spectral measure of `[0,1/4)` is bounded by the
negative Euler characteristic of the same finite-area quotient. -/
theorem actual_full_small_point_count_from_signed_cores
    (K : Subgroup SL(2, ℝ)) [DiscreteTopology K] [IsCancelSMul K ℍ]
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph K)) :
    ClassicalActualSmallSpectrumTopologicalTarget K hG := by
  obtain ⟨Γ,l,hGroup,_⟩ := WP.Spectral.RelativeGeodesic.exists_surface_group_with_original_free_matrix_deck K
  subst K
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact actual_full_small_point_count_of_original_native_lift (Deck Γ) l hG

end WP.V5.Spectral.Classical
