import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalHeatCutoff
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.ProjectedLength
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction

/-! Pull back a genuine Lipschitz function of the regularized metric to
the original weak form without assuming it is C1 across triangulation
edges. All local derivatives live on the unchanged hyperbolic quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal
open WP.V5.Task2.CriticalMoving
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance filledPullbackDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance filledPullbackFree : IsCancelSMul C.lift.group ℍ := C.free

/-- Exact path bound through a convex old coordinate set, using the
actual new conformal coefficient on that very set. -/
theorem filled_intrinsic_dist_le_on_convex_coordinate_set (K : Set ℂ) (hK : Convex ℝ K)
    (hU : ∀ z ∈ K, 0 < z.im) (M : ℝ) (hM : ∀ z ∈ K, oldWeight C z ≤ M)
    (z w : ℂ) (hz : z ∈ K) (hw : w ∈ K) :
    intrinsicEDist (actualWeight C) (oldProjection C z) (oldProjection C w) ≤
      ENNReal.ofReal (Real.sqrt M*‖w-z‖) := by
  let γ := flatSegment z w
  have hγ (t : ℝ) : γ t ∈ K := by
    let v := Real.smoothTransition t
    have hv : v ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have h := hK hz hw (a:=1-v) (b:=v) (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel _ _)
    have he : γ t = (1-v) • z + v • w := by
      change z+v • (w-z) = _
      rw [smul_sub,sub_smul,one_smul]
      abel
    exact he.symm ▸ h
  have h := intrinsicEDist_le_old_projection_integral C γ (flatSegment_c1 z w)
    (fun t => hU _ (hγ t))
  simp only [γ,flatSegment_zero,flatSegment_one] at h
  apply h.trans
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),←flatSegment_length z w,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM _ (hγ t))) (norm_nonneg _))

private theorem oldProj_dist_le_on_convex_coordinate_set (root : FilledPoint C.lift.group)
    (K : Set ℂ) (hK : Convex ℝ K) (hU : ∀ z ∈ K, 0 < z.im)
    (M : ℝ) (hM : ∀ z ∈ K, oldWeight C z ≤ M) (z w : ℂ) (hz : z ∈ K) (hw : w ∈ K) :
    let X := sourcePointed C root
    letI : MetricSpace X := X.metric
    dist (α:=X) (oldProjection C z) (oldProjection C w) ≤ Real.sqrt M*‖w-z‖ := by
  let X := sourcePointed C root
  let m := sourceGeometry C root
  let : MetricSpace X := X.metric
  change dist (α:=X) (oldProjection C z) (oldProjection C w) ≤ _
  have h := filled_intrinsic_dist_le_on_convex_coordinate_set C K hK hU M hM z w hz hw
  rw [←m.metric_eq] at h
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) |>.mp h

private theorem filled_pullback_plane_lipschitzOn (root : FilledPoint C.lift.group)
    (F : (sourcePointed C root).Carrier → ℝ)
    (L : NNReal)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric; LipschitzWith L F)
    (Q : Set Plane) (hQ : IsCompact Q) (hQsub : Q ⊆ upperPlane) :
    ∃ U, IsOpen U ∧ Q ⊆ U ∧ ∃ B : NNReal, LipschitzOnWith B
      (originalRealLift C.lift.group (fun q => F (oldPoint C.lift.group q))) U := by
  let e := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  change LipschitzWith L F at hF
  by_cases hn : Q.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn hn continuous_snd.continuousOn
    let a := p.2/2
    have ha : 0 < a := half_pos (hQsub hp)
    obtain ⟨R,hR⟩ := hQ.bddAbove_image ((continuous_norm.comp e.continuous).continuousOn)
    let K := closedBall (0:ℂ) (R+1) ∩ {z : ℂ | a ≤ z.im}
    let U : Set Plane := e ⁻¹' (ball (0:ℂ) (R+1) ∩ {z : ℂ | a < z.im})
    have hU : IsOpen U := (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).preimage e.continuous
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hConv : Convex ℝ K := (convex_closedBall _ _).inter
      (convex_halfSpace_ge Complex.imCLM.isLinear a)
    have hPos (z : ℂ) (hz : z ∈ K) : 0 < z.im := ha.trans_le hz.2
    have hQU : Q ⊆ U := by
      intro q hq
      have hn : ‖e q‖ ≤ R := hR ⟨q,hq,rfl⟩
      have hIm : a < (e q).im := (half_lt_self (hQsub hp)).trans_le (hmin hq)
      refine ⟨?_,hIm⟩
      simpa only [mem_ball,dist_zero_right] using hn.trans_lt (lt_add_one R)
    have hUK (q : Plane) (hq : q ∈ U) : e q ∈ K := ⟨ball_subset_closedBall hq.1,le_of_lt (show a < _ from hq.2)⟩
    have hCon : ContinuousOn (oldWeight C) K := fun z hz =>
      (oldWeight_smoothAt C z (hPos z hz)).continuousAt.continuousWithinAt
    have hnK : K.Nonempty := ⟨e p,hUK p (hQU hp)⟩
    obtain ⟨zM,hzM,hmax⟩ := hK.exists_isMaxOn hnK hCon
    let M := oldWeight C zM
    let B : NNReal := L*(Real.sqrt M).toNNReal*‖e‖₊
    refine ⟨U,hU,hQU,B,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro p' hp' q' hq'
    have heOld (p : Plane) (h : p ∈ U) :
        originalRealLift C.lift.group (fun q => F (oldPoint C.lift.group q)) p =
          F (oldProjection C (e p)) := by
      have hp₂ : 0 < p.2 := hPos _ (hUK p h)
      rw [originalRealLift,dite_eq_left hp₂,oldProjection]
      change _ = F (oldPoint C.lift.group
        (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex ⟨p.1,p.2⟩)))
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp₂]
    rw [heOld p' hp',heOld q' hq']
    calc
      _ ≤ (L:ℝ) * dist (α:=X) (oldProjection C (e p')) (oldProjection C (e q')) :=
        hF.dist_le_mul _ _
      _ ≤ (L:ℝ)*(Real.sqrt M*‖e q'-e p'‖) := mul_le_mul_of_nonneg_left
        (oldProj_dist_le_on_convex_coordinate_set C root K hConv hPos M (fun _ hz => hmax hz)
          _ _ (hUK _ hp') (hUK _ hq')) L.2
      _ ≤ (B:ℝ)*dist p' q' := by
        have hN : ‖e q'-e p'‖ ≤ ‖e‖*dist p' q' := by
          rw [←map_sub,dist_comm p' q',dist_eq_norm]
          exact e.le_opNorm _
        calc
          _ = ((L:ℝ)*Real.sqrt M)*‖e q'-e p'‖ := by ring
          _ ≤ ((L:ℝ)*Real.sqrt M)*(‖e‖*dist p' q') :=
            mul_le_mul_of_nonneg_left hN (mul_nonneg L.2 (Real.sqrt_nonneg M))
          _ = _ := by
            simp only [B,NNReal.coe_mul,Real.coe_toNNReal _ (Real.sqrt_nonneg M),coe_nnnorm]
            ring
  · refine ⟨∅,isOpen_empty,(not_nonempty_iff_eq_empty.mp hn).le,0,?_⟩
    exact LipschitzOnWith.of_dist_le_mul (by simp)

/-- The actual affine pullback is locally Lipschitz in every old
hyperbolic chart. Its coefficient bound is local to that chart. -/
theorem filled_lipschitz_pullback_old_local_charts (root : FilledPoint C.lift.group)
    (F : (sourcePointed C root).Carrier → ℝ) (L : NNReal)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric; LipschitzWith L F) :
    ∀ p ∈ upperPlane, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ B : NNReal, LipschitzOnWith B
      (originalRealLift C.lift.group (F ∘ oldPoint C.lift.group)) U := by
  intro p hp
  obtain ⟨U,hU,hPU,B,hLip⟩ := filled_pullback_plane_lipschitzOn C root F L hF
    {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  exact ⟨U,hU,hPU (mem_singleton p),B,hLip⟩

/-- Genuine weak derivatives of the original pullback. The exact
pointwise lineDeriv fields come from the same old quotient function even
if its filled interpolant crosses any finite triangulation seams. -/
theorem filled_lipschitz_pullback_old_weakGradient (root : FilledPoint C.lift.group)
    (F : (sourcePointed C root).Carrier → ℝ) (L : NNReal)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric; LipschitzWith L F) :
    let u : OrbitSurface C.lift.group → ℝ := fun q => F (oldPoint C.lift.group q)
    let g := originalRealLift C.lift.group u
    IsWeakGradient C.lift.group (fun q => (u q : ℂ))
      (fun p => ((lineDeriv ℝ g p (1,0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ g p (0,1) : ℝ) : ℂ)) := by
  dsimp only
  have hEq : planeLift C.lift.group (fun q => (F (oldPoint C.lift.group q) : ℂ)) =
      fun p => (originalRealLift C.lift.group (fun q => F (oldPoint C.lift.group q)) p : ℂ) := by
    funext p
    unfold planeLift ActualPDE.zeroExtendedLift originalRealLift
    by_cases h : 0 < p.2 <;> simp [h]
  unfold IsWeakGradient
  rw [hEq]
  apply weakGradientOn_of_compact_neighborhood
  intro K hK hKsub
  obtain ⟨U,hU,hKU,B,hLip⟩ := filled_pullback_plane_lipschitzOn C root F L hF K hK hKsub
  exact ⟨U,hU,hKU,weakGradientOn_real_lipschitz hU hLip⟩

end WP.V5.Spectral.PlanarCutoffs
