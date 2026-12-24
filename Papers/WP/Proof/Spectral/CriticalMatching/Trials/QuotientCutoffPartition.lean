import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth compactly supported partition on the original upper half-plane.
Its deck translates sum to one over the prescribed compact quotient support. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter Topology Function
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups Topology Pointwise

namespace WP.V5.Task2.CriticalMoving.ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

/-- Periodization by the actual deck action, written in the original
complex chart. The sum is locally finite at each point of the upper half-plane. -/
def orbitPeriodized (χ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑' γ : Γ, χ (mobiusComplex (γ : SL(2,ℝ)) z)

omit [DiscreteTopology Γ] in
private theorem mobius_eq_coe_smul (γ : Γ) (z : ℍ) :
    mobiusComplex (γ : SL(2,ℝ)) (z : ℂ) = ((γ • z : ℍ) : ℂ) := by
  unfold mobiusComplex
  rw [UpperHalfPlane.ofComplex_apply]
  rfl

/-- A bounded upstairs support gives a finite list of relevant decks
throughout an open neighborhood of each actual upstairs point. -/
theorem orbitPeriodized_eventually_finite {E : Type*} [Zero E] (χ : ℂ → E) {o : ℍ} {R : ℝ}
    (hSupport : ∀ z : ℍ, χ (z : ℂ) ≠ 0 → dist o z ≤ R) (z : ℍ) :
    ∃ s : Finset Γ, ∀ᶠ w in 𝓝 (z : ℂ), ∀ γ ∉ s,
      χ (mobiusComplex (γ : SL(2,ℝ)) w) = 0 := by
  classical
  let h := finite_bounded_deck_displacement Γ z (dist z o + R + 1)
  refine ⟨h.toFinset,?_⟩
  have hOpen : IsOpen ((fun y : ℍ => (y : ℂ)) '' ball z 1) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hZ : (z : ℂ) ∈ (fun y : ℍ => (y : ℂ)) '' ball z 1 :=
    ⟨z,mem_ball_self zero_lt_one,rfl⟩
  filter_upwards [hOpen.mem_nhds hZ] with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  intro γ hγ
  by_contra hn
  have hn' : χ ((γ • y : ℍ) : ℂ) ≠ 0 := by
    simpa only [mobius_eq_coe_smul Γ γ y] using hn
  have hY := hSupport (γ • y) hn'
  have hXY : dist (γ • y) (γ • z) = dist y z := (isometry_smul ℍ (γ : SL(2,ℝ))).dist_eq _ _
  have hd := dist_triangle z o (γ • z)
  have hg := dist_triangle o (γ • y) (γ • z)
  exact hγ (h.mem_toFinset.mpr (by
    change dist z (γ • z) ≤ dist z o + R + 1
    linarith [mem_ball.mp hy]))

theorem contDiffAt_orbitPeriodized {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {o : ℍ} {R : ℝ} (hSupport : ∀ z : ℍ, χ (z : ℂ) ≠ 0 → dist o z ≤ R)
    (z : ℍ) : ContDiffAt ℝ (⊤ : ℕ∞) (orbitPeriodized Γ χ) (z : ℂ) := by
  obtain ⟨s,hs⟩ := orbitPeriodized_eventually_finite Γ χ hSupport z
  classical
  have he : orbitPeriodized Γ χ =ᶠ[𝓝 (z : ℂ)]
      (fun w => ∑ γ ∈ s, χ (mobiusComplex (γ : SL(2,ℝ)) w)) := by
    filter_upwards [hs] with w hw
    exact tsum_eq_sum hw
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiffAt.sum
  intro γ hγ
  have hM := UpperHalfPlane.analyticAt_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2,ℝ))) (by simp) z
  change AnalyticAt ℂ (mobiusComplex (γ : SL(2,ℝ))) (z : ℂ) at hM
  exact hχ.contDiffAt.comp (z : ℂ) (hM.contDiffAt.restrict_scalars ℝ)

omit [DiscreteTopology Γ] in
theorem orbitPeriodized_smul (χ : ℂ → ℝ) (γ : Γ) (z : ℍ) :
    orbitPeriodized Γ χ ((γ • z : ℍ) : ℂ) = orbitPeriodized Γ χ (z : ℂ) := by
  simp_rw [orbitPeriodized, mobius_eq_coe_smul, ← mul_smul]
  exact (Equiv.mulRight γ).tsum_eq (fun δ : Γ => χ ((δ • z : ℍ) : ℂ))


omit [DiscreteTopology Γ] in
/-- An ordinary smooth cutoff in the complex chart. Its support stays
inside the stated compact hyperbolic ball. -/
theorem exists_upperBall_smooth_cutoff (o : ℍ) (R : ℝ) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ (fun z : ℍ => (z : ℂ)) '' closedBall o (R + 1) ∧
      (∀ z : ℍ, z ∈ closedBall o R → χ (z : ℂ) = 1) ∧ ∀ z, 0 ≤ χ z := by
  let coeH : ℍ → ℂ := fun z => z
  let U := coeH '' ball o (R + 1)
  let K := coeH '' closedBall o R
  let L := coeH '' closedBall o (R + 1)
  have hU : IsOpen U := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hK : IsClosed K := ((isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe).isClosed
  have hL : IsCompact L := (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
  have hKU : K ⊆ U := image_mono (closedBall_subset_ball (lt_add_one R))
  have hUL : U ⊆ L := image_mono ball_subset_closedBall
  obtain ⟨χ,hχ,hRange,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hK hKU
  refine ⟨χ,hχ,closure_minimal (hSupp ▸ hUL) hL.isClosed,
    fun z hz => (hOne _).mp ⟨z,hz,rfl⟩,fun z => (hRange (mem_range_self z)).1⟩

/-- A smooth nonnegative function of compact support in the upper half-plane
whose translates sum to one above the given closed ball in the actual quotient. -/
theorem exists_quotient_cutoff_partition [IsCancelSMul Γ ℍ] (o : ℍ) (R : ℝ) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ (fun z : ℍ => (z : ℂ)) '' closedBall o (R + 1) ∧
      (∀ w, 0 ≤ ψ w) ∧ ∀ z : ℍ,
      dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) ≤ R →
        orbitPeriodized Γ ψ (z : ℂ) = 1 := by
  classical
  let L := (fun z : ℍ => (z : ℂ)) '' closedBall o (R + 1)
  have hL : IsCompact L := (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
  have hLH : L ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    rintro _ ⟨z,_,rfl⟩
    exact z.im_pos
  obtain ⟨χ,hχ,hSupp,hOne,hχ_nonneg⟩ := exists_upperBall_smooth_cutoff o R
  have hχ_bounds (z : ℍ) (hz : χ (z : ℂ) ≠ 0) : dist o z ≤ R + 1 := by
    obtain ⟨w,hw,hEq⟩ := hSupp (subset_closure hz)
    have he : w = z := UpperHalfPlane.coe_injective hEq
    subst w
    rw [dist_comm]
    exact mem_closedBall.mp hw
  let P := orbitPeriodized Γ χ
  have hP_nonneg (w : ℂ) : 0 ≤ P w := tsum_nonneg fun _ => hχ_nonneg _
  let d (w : ℂ) : ℝ := P w + (1 - Real.smoothTransition (2 * P w))
  have hd_pos (w : ℂ) : 0 < d w := by
    by_cases hZero : P w = 0
    · simp [d,hZero]
    · exact add_pos_of_pos_of_nonneg ((hP_nonneg w).lt_of_ne (Ne.symm hZero))
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  let ψ (w : ℂ) : ℝ := χ w / d w
  have hSub : support ψ ⊆ L := by
    intro w hw
    apply hSupp
    apply subset_closure
    exact fun hzero : χ w = 0 => hw (by simp [ψ,hzero])
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : 0 < w.im
    · let z : ℍ := ⟨w,hw⟩
      have hP : ContDiffAt ℝ (⊤ : ℕ∞) P w :=
        contDiffAt_orbitPeriodized Γ hχ hχ_bounds z
      have hd : ContDiffAt ℝ (⊤ : ℕ∞) d w :=
        hP.add (contDiffAt_const.sub
          (Real.smoothTransition.contDiffAt.comp w (contDiffAt_const.mul hP)))
      exact hχ.contDiffAt.div hd (hd_pos w).ne'
    · have hwL : w ∈ Lᶜ := fun hwL => hw (hLH hwL)
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hwL] with v hv
      exact notMem_support.mp (fun hvS => hv (hSub hvS))
  have hCl : tsupport ψ ⊆ L := closure_minimal hSub hL.isClosed
  refine ⟨ψ,hSmooth,hL.of_isClosed_subset isClosed_closure hCl,hCl,
    fun w => div_nonneg (hχ_nonneg w) (hd_pos w).le,?_⟩
  intro z hz
  have hx : OrbitSurface.projection Γ z ∈
      OrbitSurface.projection Γ '' closedBall o R := by
    rw [OrbitSurface.image_closedBall_projection Γ o R]
    exact hz
  obtain ⟨y,hy,hproj⟩ := hx
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ z y).mp hproj.symm
  have hHit : χ (mobiusComplex (γ : SL(2,ℝ)) (z : ℂ)) = 1 := by
    rw [mobius_eq_coe_smul Γ γ z,hγ]
    exact hOne y hy
  obtain ⟨s,hs⟩ := orbitPeriodized_eventually_finite Γ χ hχ_bounds z
  have hSummable : Summable (fun δ : Γ => χ (mobiusComplex (δ : SL(2,ℝ)) (z : ℂ))) :=
    summable_of_hasFiniteSupport (s.finite_toSet.subset (fun δ hδ => by
      by_contra hnot
      exact hδ (hs.self_of_nhds δ hnot)))
  have hPone : 1 ≤ P (z : ℂ) := by
    rw [← hHit]
    exact hSummable.le_tsum γ (fun δ _ => hχ_nonneg _)
  have hdP : d (z : ℂ) = P (z : ℂ) := by
    dsimp only [d]
    rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self,add_zero]
  have hDen (δ : Γ) :
      d (mobiusComplex (δ : SL(2,ℝ)) (z : ℂ)) = P (z : ℂ) := by
    rw [mobius_eq_coe_smul Γ δ z]
    change P ((δ • z : ℍ) : ℂ) +
      (1 - Real.smoothTransition (2 * P ((δ • z : ℍ) : ℂ))) = P (z : ℂ)
    have he : P ((δ • z : ℍ) : ℂ) = P (z : ℂ) := orbitPeriodized_smul Γ χ δ z
    rw [he]
    exact hdP
  change (∑' δ : Γ, χ (mobiusComplex (δ : SL(2,ℝ)) (z : ℂ)) /
    d (mobiusComplex (δ : SL(2,ℝ)) (z : ℂ))) = 1
  simp_rw [hDen]
  rw [tsum_div_const]
  exact div_self (one_pos.trans_le hPone).ne'

end WP.V5.Task2.CriticalMoving.ActualOperator
