import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.PlaneGreenProfile
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenMinimality
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-! The genuine Poincaré series controls the plane Green series locally
uniformly in the original upper-half-plane coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology BigOperators

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.GeodesicFlow

/-- The explicit plane pole has a two-sided bounded logarithmic remainder.
This half uses (1-e^{-r} \le r). -/
theorem planarGreenRadial_lower_log_remainder {r : ℝ} (hr : 0 < r) :
    -(2*Real.pi)⁻¹ * Real.log r ≤ planarGreenRadial r := by
  let e := Real.exp (-r)
  have he : 0 < e := Real.exp_pos _
  have he₁ : e < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)
  have hE : Real.exp (-(r/2)) = Real.exp (r/2)*e := by
    dsimp [e]
    rw [←Real.exp_add]
    congr 1
    ring
  have hT : Real.tanh (r/2) = (1-e)/(1+e) := by
    rw [Real.tanh_eq,hE,←mul_one_sub,←mul_one_add]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  have ht : (1-e)/(1+e) ≤ r := by
    have hR := Real.add_one_le_exp (-r)
    change -r + 1 ≤ e at hR
    have hD : (1-e)/(1+e) ≤ 1-e :=
      div_le_self (sub_nonneg.mpr he₁.le) (by linarith only [he])
    exact hD.trans (by linarith only [hR])
  have hL := Real.log_le_log (div_pos (sub_pos.mpr he₁) (by positivity)) ht
  rw [planarGreenRadial_eq_log_tanh,hT]
  exact mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr (by positivity))

private theorem orbital_green_term_eventually_norm_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o a z : ℍ) (R : ℝ) :
    ∀ᶠ γ : Γ in cofinite, ∀ w ∈ closedBall a R,
      ‖actualPlaneGreenLift (γ • o) (w : ℂ)‖ ≤
        (3/(2*Real.pi)*Real.exp (dist z a + R))*Real.exp (-dist z (γ • o)) := by
  let K := Real.log 2 + R
  have hFinite : {γ : Γ | dist a (γ • o) ≤ K}.Finite := by
    apply (FreeLoops.finite_bounded_deck_displacement Γ o (dist o a + K)).subset
    intro γ hγ
    exact (dist_triangle o a (γ • o)).trans (add_le_add le_rfl hγ)
  filter_upwards [hFinite.compl_mem_cofinite] with γ hγ w hw
  change R ≥ dist w a at hw
  have h1 := dist_triangle a w (γ • o)
  have h2 := dist_triangle z a (γ • o)
  rw [dist_comm a w] at h1
  have ha : K < dist a (γ • o) := lt_of_not_ge hγ
  have hTail : Real.log 2 ≤ dist w (γ • o) := by
    dsimp [K] at ha
    linarith only [ha,h1,hw]
  have hExp := Real.exp_monotone (show -dist w (γ • o) ≤
      dist z a + R - dist z (γ • o) by linarith only [h1,h2,hw])
  rw [sub_eq_add_neg,Real.exp_add] at hExp
  obtain ⟨hLo,hHi⟩ := planarGreenRadial_exp_bounds hTail
  rw [actualPlaneGreenLift_coe,Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity) hLo)]
  calc
    _ ≤ 3*Real.exp (-dist w (γ • o))/(2*Real.pi) := hHi
    _ = (3/(2*Real.pi))*Real.exp (-dist w (γ • o)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hExp (by positivity)

/-- The original plane Green terms indexed by any fixed subset of the deck
group converge uniformly on each bounded ball when the Poincaré series
converges. This also gives uniform convergence of the tail across one pole
after its term is removed. -/
theorem original_orbital_green_tendstoUniformlyOn_closedBall
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o a z : ℍ) (R : ℝ) (I : Set Γ)
    (hs : Summable (fun γ : Γ => Real.exp (-dist z (γ • o)))) :
    TendstoUniformlyOn
      (fun s : Finset Γ => fun w : ℍ =>
        ∑ γ ∈ s, I.indicator (fun g : Γ => actualPlaneGreenLift (g • o) (w : ℂ)) γ)
      (fun w : ℍ =>
        ∑' γ : Γ, I.indicator (fun g : Γ => actualPlaneGreenLift (g • o) (w : ℂ)) γ)
      atTop (closedBall a R) := by
  apply tendstoUniformlyOn_tsum_of_cofinite_eventually
    (hs.mul_left (3/(2*Real.pi)*Real.exp (dist z a + R)))
  filter_upwards [orbital_green_term_eventually_norm_le Γ o a z R] with γ hγ w hw
  by_cases h : γ ∈ I
  · rw [indicator_of_mem h]
    exact hγ w hw
  · rw [indicator_of_notMem h,norm_zero]
    positivity

private theorem original_orbital_green_summable_at
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z w : ℍ)
    (hs : Summable (fun γ : Γ => Real.exp (-dist z (γ • o)))) :
    Summable (fun γ : Γ => planarGreenRadial (dist w (γ • o))) := by
  apply (hs.mul_left (3/(2*Real.pi)*Real.exp (dist z w + 1))).of_norm_bounded_eventually
  filter_upwards [orbital_green_term_eventually_norm_le Γ o w z 1] with γ hγ
  simpa only [actualPlaneGreenLift_coe] using hγ w (mem_closedBall_self zero_le_one)

private noncomputable def orbital_displacement_window
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) (n : ℕ) : Finset Γ :=
  (FreeLoops.finite_bounded_deck_displacement Γ o (n : ℝ)).toFinset

private theorem orbital_displacement_window_tendsto
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) :
    Tendsto (orbital_displacement_window Γ o) atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  obtain ⟨M,hM⟩ : BddAbove ((fun γ : Γ => dist o (γ • o)) '' (s : Set Γ)) :=
    (s.finite_toSet.image _).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_ge M
  filter_upwards [eventually_ge_atTop N] with n hn γ hγ
  have hB : dist o (γ • o) ≤ M := hM ⟨γ,hγ,rfl⟩
  unfold orbital_displacement_window
  rw [Set.Finite.mem_toFinset]
  exact (hB.trans hN).trans (Nat.cast_le.mpr hn)

/-- The convergent orbital sum is harmonic in the actual complex charts
away from the orbit of the chosen pole. -/
theorem actual_orbital_green_lift_harmonicAt
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o a z : ℍ)
    (ha : OrbitSurface.projection Γ a ≠ OrbitSurface.projection Γ o)
    (hs : Summable (fun γ : Γ => Real.exp (-dist z (γ • o)))) :
    HarmonicAt (fun w : ℂ => ∑' γ : Γ, actualPlaneGreenLift (γ • o) w) (a : ℂ) := by
  classical
  let O : Set ℍ := (OrbitSurface.projection Γ) ⁻¹' ({OrbitSurface.projection Γ o}ᶜ)
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)
  have haO : a ∈ O := ha
  let V := UpperHalfPlane.coe '' (O ∩ ball a 1)
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (hO.inter isOpen_ball)
  have haV : (a : ℂ) ∈ V := ⟨a,⟨haO,mem_ball_self zero_lt_one⟩,rfl⟩
  obtain ⟨r,hr,hDisk⟩ := Metric.isOpen_iff.mp hV _ haV
  let D := ball (a : ℂ) r
  let S (n : ℕ) (w : ℂ) := ∑ γ ∈ orbital_displacement_window Γ o n, actualPlaneGreenLift (γ • o) w
  let F (w : ℂ) := ∑' γ : Γ, actualPlaneGreenLift (γ • o) w
  have hP (w : ℂ) (hw : w ∈ D) :
      (UpperHalfPlane.ofComplex w : ℂ) = w ∧ UpperHalfPlane.ofComplex w ∈ O ∩ ball a 1 := by
    obtain ⟨q,hq,rfl⟩ := hDisk hw
    have hq' : UpperHalfPlane.ofComplex (q : ℂ) = q :=
      UpperHalfPlane.ofComplex_apply_of_im_pos q.im_pos
    rw [hq']
    exact ⟨rfl,hq⟩
  have hH : ∀ᶠ n in atTop, HarmonicOnNhd (S n) D := by
    apply Eventually.of_forall
    intro n w hw
    obtain ⟨q,hq,rfl⟩ := hDisk hw
    have hEach (γ : Γ) : HarmonicAt (actualPlaneGreenLift (γ • o)) (q : ℂ) := by
      apply actualPlaneGreenLift_harmonicAt
      intro he
      exact hq.1 (he ▸ OrbitSurface.projection_smul Γ γ o)
    unfold S
    induction orbital_displacement_window Γ o n using Finset.induction_on with
    | empty =>
      rw [show (fun w : ℂ => ∑ γ ∈ (∅ : Finset Γ), actualPlaneGreenLift (γ • o) w) =
        fun _ : ℂ => (0 : ℝ) from funext fun _ => Finset.sum_empty]
      exact harmonicAt_const _
    | @insert γ t hg ih =>
      have he : (fun w : ℂ => ∑ g ∈ insert γ t, actualPlaneGreenLift (g • o) w) =
          actualPlaneGreenLift (γ • o) +
            (fun w : ℂ => ∑ g ∈ t, actualPlaneGreenLift (g • o) w) := by
        funext w
        simp only [Finset.sum_insert hg,Pi.add_apply]
      rw [he]
      exact (hEach γ).add ih
  have hU := original_orbital_green_tendstoUniformlyOn_closedBall Γ o a z 1 univ hs
  simp only [indicator_univ] at hU
  have hU' : TendstoUniformlyOn S F atTop D := by
    have hC := (hU.comp UpperHalfPlane.ofComplex).mono
      (show D ⊆ UpperHalfPlane.ofComplex ⁻¹' closedBall a 1 from
        fun w hw => ball_subset_closedBall (hP w hw).2.2)
    intro v hv
    filter_upwards [(orbital_displacement_window_tendsto Γ o).eventually (hC v hv)] with n hn w hw
    simpa only [S,F,Function.comp_apply,(hP w hw).1] using hn w hw
  exact harmonic_at_of_uniform_limit_on_disk (a : ℂ) r hr S F hH hU'

/-- The particular normalized potential on the original quotient, obtained
by summing the literal plane kernels on the same group orbit. -/
def actualOrbitalGreen
    (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : OrbitSurface Γ → ℝ :=
  OrbitSurface.descend Γ (fun w => ∑' γ : Γ, planarGreenRadial (dist w (γ • o))) (by
    intro g w
    calc
      _ = ∑' γ : Γ, planarGreenRadial (dist w ((g⁻¹ * γ) • o)) := by
        apply tsum_congr
        intro γ
        congr 1
        calc
          dist (g • w) (γ • o) = dist (g • w) (g • ((g⁻¹ * γ) • o)) := by
            rw [mul_smul,smul_inv_smul]
          _ = _ := (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq _ _
      _ = _ := (Equiv.mulLeft (g⁻¹ : Γ)).tsum_eq
        (fun γ : Γ => planarGreenRadial (dist w (γ • o))))

@[simp] theorem actualOrbitalGreen_projection
    (Γ : Subgroup SL(2, ℝ)) (o w : ℍ) :
    actualOrbitalGreen Γ o (OrbitSurface.projection Γ w) =
      ∑' γ : Γ, planarGreenRadial (dist w (γ • o)) := rfl

private theorem original_orbital_tail_continuousAt
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o z : ℍ) (hs : Summable (fun γ : Γ => Real.exp (-dist z (γ • o)))) :
    ContinuousAt (fun w : ℍ => ∑' γ : Γ, ((({(1 : Γ)} : Finset Γ) : Set Γ)ᶜ).indicator
          (fun g : Γ => actualPlaneGreenLift (g • o) (w : ℂ)) γ) o := by
  classical
  obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ o
  let K := closedBall o (r/2)
  let I : Set Γ := (({(1 : Γ)} : Finset Γ) : Set Γ)ᶜ
  let f (γ : Γ) (w : ℍ) := I.indicator
    (fun g : Γ => actualPlaneGreenLift (g • o) (w : ℂ)) γ
  have hU : TendstoUniformlyOn (fun s : Finset Γ => fun w : ℍ => ∑ γ ∈ s, f γ w)
      (fun w : ℍ => ∑' γ : Γ, f γ w) atTop K :=
    original_orbital_green_tendstoUniformlyOn_closedBall Γ o o z (r/2) I hs
  have hBall : K ⊆ ball o r := closedBall_subset_ball (half_lt_self hr)
  have hC (γ : Γ) : ContinuousOn (f γ) K := by
    by_cases hγ : γ ∈ I
    · intro w hw
      have hne : w ≠ γ • o := by
        intro he
        have hwO : w = o := by
          have hProj : OrbitSurface.projection Γ w = OrbitSurface.projection Γ o := by
            rw [he,OrbitSurface.projection_smul]
          exact congrArg Subtype.val (hI.injective (a₁ := ⟨w,hBall hw⟩)
            (a₂ := ⟨o,mem_ball_self hr⟩) hProj)
        apply hγ
        have hAct : γ • o = o := he.symm.trans hwO
        change γ ∈ ({1} : Finset Γ)
        exact Finset.mem_singleton.mpr (IsCancelSMul.eq_one_of_smul hAct)
      have hEq : f γ = actualPlaneGreenLift (γ • o) ∘ UpperHalfPlane.coe :=
        funext fun w => indicator_of_mem hγ _
      rw [hEq]
      exact ((actualPlaneGreenLift_harmonicAt _ _ hne).1.continuousAt.comp
        UpperHalfPlane.continuous_coe.continuousAt).continuousWithinAt
    · have hEq : f γ = fun _ => 0 := funext fun w => indicator_of_notMem hγ _
      rw [hEq]
      exact continuousOn_const
  have hSum (s : Finset Γ) : ContinuousOn (fun w : ℍ => ∑ γ ∈ s, f γ w) K := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun w : ℍ => ∑ γ ∈ (∅ : Finset Γ), f γ w) = fun _ : ℍ => (0 : ℝ) from
        funext fun _ => Finset.sum_empty]
      exact continuousOn_const
    | @insert γ s hγ ih =>
      rw [show (fun w : ℍ => ∑ g ∈ insert γ s, f g w) =
        (fun w : ℍ => f γ w + ∑ g ∈ s, f g w) from
          funext fun w => Finset.sum_insert hγ]
      exact (hC γ).add ih
  exact (hU.continuousOn (Eventually.of_forall hSum).frequently).continuousAt
    (closedBall_mem_nhds _ (half_pos hr))

/-- The orbital potential is the genuine nonnegative harmonic candidate
with the same normalized logarithmic pole on the original quotient. -/
theorem actual_orbital_green_normalized
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o z : ℍ) (hs : Summable (fun γ : Γ => Real.exp (-dist z (γ • o)))) :
    (∀ q ≠ OrbitSurface.projection Γ o, 0 ≤ actualOrbitalGreen Γ o q) ∧
      (∀ w : ℍ, OrbitSurface.projection Γ w ≠ OrbitSurface.projection Γ o →
        HarmonicAt (realComplexLift Γ (actualOrbitalGreen Γ o)) (w : ℂ)) ∧
      (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
        |actualOrbitalGreen Γ o q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C) := by
  classical
  let π := OrbitSurface.projection Γ
  constructor
  · intro q hq
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [actualOrbitalGreen_projection]
    apply tsum_nonneg
    intro γ
    apply (planarGreenRadial_pos (dist_pos.mpr ?_)).le
    intro he
    exact hq (he ▸ OrbitSurface.projection_smul Γ γ o)
  constructor
  · intro w hw
    apply (harmonicAt_congr_nhds ?_).mp (actual_orbital_green_lift_harmonicAt Γ o w z hw hs)
    change ∀ᶠ v : ℂ in 𝓝 (w : ℂ),
      (∑' γ : Γ, actualPlaneGreenLift (γ • o) v) =
        realComplexLift Γ (actualOrbitalGreen Γ o) v
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq w,eventually_map]
    exact Eventually.of_forall fun v => by
      simp only [actualPlaneGreenLift_coe,realComplexLift_projection,actualOrbitalGreen_projection]
  · let I : Set Γ := (({(1 : Γ)} : Finset Γ) : Set Γ)ᶜ
    let T (w : ℍ) := ∑' γ : Γ, I.indicator
      (fun g : Γ => actualPlaneGreenLift (g • o) (w : ℂ)) γ
    have hTC : ContinuousAt T o := original_orbital_tail_continuousAt Γ o z hs
    let B := |T o| + 1
    have hB : T ⁻¹' {t : ℝ | |t| < B} ∈ 𝓝 o := by
      have hBo : |T o| < B := lt_add_of_pos_right _ zero_lt_one
      have hTC' : ContinuousAt (fun w : ℍ => |T w|) o :=
        continuous_abs.continuousAt.comp hTC
      exact hTC' (isOpen_Iio.mem_nhds (show |T o| ∈ Iio B from hBo))
    have hDecomp (w : ℍ) : actualOrbitalGreen Γ o (π w) =
        planarGreenRadial (dist w o) + T w := by
      have h := (original_orbital_green_summable_at Γ o z w hs).sum_add_tsum_subtype_compl
        ({(1 : Γ)} : Finset Γ)
      rw [actualOrbitalGreen_projection,show T w =
        ∑' γ : Γ, I.indicator (fun g : Γ => planarGreenRadial (dist w (g • o))) γ from
          tsum_congr fun γ => by simp only [actualPlaneGreenLift_coe],← tsum_subtype]
      let e : {γ : Γ // γ ∉ ({1} : Finset Γ)} ≃ I := Equiv.subtypeEquivRight fun _ => Iff.rfl
      have hE := e.tsum_eq (fun g : I => planarGreenRadial (dist w ((g : Γ) • o)))
      rw [← hE]
      have heVal (g : {γ : Γ // γ ∉ ({1} : Finset Γ)}) : ((e g : I) : Γ) = (g : Γ) := rfl
      simp only [heVal]
      simpa only [Finset.sum_singleton,one_smul] using h.symm
    obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ o
    obtain ⟨U,hUB,hU,hoU⟩ := _root_.mem_nhds_iff.mp hB
    let V := U ∩ ball o (min r 1)
    have hV : IsOpen V := hU.inter isOpen_ball
    have hoV : o ∈ V := ⟨hoU,mem_ball_self (lt_min hr zero_lt_one)⟩
    have hImg : IsOpen (π '' V) := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hV
    let C := (2*Real.pi)⁻¹ * Real.log (2*Real.cosh 1) + B
    refine ⟨C,?_⟩
    filter_upwards [nhdsWithin_le_nhds (hImg.mem_nhds (mem_image_of_mem π hoV)),
      self_mem_nhdsWithin] with q hq hqne
    obtain ⟨w,hw,rfl⟩ := hq
    have hwne : w ≠ o := fun he => hqne (congrArg π he)
    have hwR : dist w o < min r 1 := hw.2
    have hdist : dist (π w) (π o) = dist w o := hI.dist_eq
      ⟨w,hwR.trans_le (min_le_left _ _)⟩ ⟨o,mem_ball_self hr⟩
    have hLow := planarGreenRadial_lower_log_remainder (dist_pos.mpr hwne)
    have hUp := planarGreenRadial_upper_log_remainder (dist_pos.mpr hwne)
      (hwR.le.trans (min_le_right _ _))
    have hTw : |T w| ≤ B := (show |T w| < B from hUB hw.1).le
    have hC₀ : 0 ≤ (2*Real.pi)⁻¹ * Real.log (2*Real.cosh 1) := by
      apply mul_nonneg (by positivity) (Real.log_nonneg ?_)
      have h := Real.one_le_cosh (1 : ℝ)
      linarith only [h]
    change |actualOrbitalGreen Γ o (π w) -
      (-(2*Real.pi)⁻¹ * Real.log (dist (π w) (π o)))| ≤ C
    rw [hDecomp,hdist]
    exact abs_le.mpr ⟨by dsimp [C]; linarith only [hLow,(abs_le.mp hTw).1,hC₀],
      by dsimp [C]; linarith only [hUp,(abs_le.mp hTw).2]⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
