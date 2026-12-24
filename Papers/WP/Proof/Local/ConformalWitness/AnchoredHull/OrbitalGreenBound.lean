import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.PlaneGreenProfile
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenMinimality

/-! Finite sums of the actual plane Green terms are dominated by a
positive normalized Green field of the same quotient. This yields the
actual Poincaré summability needed by Corollary 20.3. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology BigOperators

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.GeodesicFlow

private theorem original_projection_punctured_tendsto
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : ℍ) :
    Tendsto (OrbitSurface.projection Γ) (𝓝[≠] a) (𝓝[≠] (OrbitSurface.projection Γ a)) := by
  obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ a
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(OrbitSurface.continuous_projection Γ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hr),self_mem_nhdsWithin] with z hz hza
  intro he
  apply hza
  have h := hI.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨a,mem_ball_self hr⟩) he
  exact congrArg Subtype.val h

private theorem original_lift_normalized_pole_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : ℍ) (v : OrbitSurface Γ → ℝ)
    (hv : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ a),
      |v q - actualGreenLogPole Γ (OrbitSurface.projection Γ a) q| ≤ C) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a,
      |v (OrbitSurface.projection Γ z) - (-(2*Real.pi)⁻¹ * Real.log (dist z a))| ≤ C := by
  obtain ⟨C,hC⟩ := hv
  obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ a
  refine ⟨C,?_⟩
  filter_upwards [(original_projection_punctured_tendsto Γ a).eventually hC,
    nhdsWithin_le_nhds (ball_mem_nhds a hr)] with z hz hzB
  have hD : dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ a) = dist z a :=
    hI.dist_eq ⟨z,hzB⟩ ⟨a,mem_ball_self hr⟩
  simpa only [actualGreenLogPole,hD] using hz

private theorem orbital_finite_green_sum_small_far
    (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (s : Finset Γ) (e : ℝ) (he : 0 < e) :
    ∃ R : ℝ, ∀ z : ℍ, R ≤ dist z UpperHalfPlane.I →
      (∑ γ ∈ s, planarGreenRadial (dist z (γ • o))) ≤ e := by
  let c : ℝ := e / ((s.card : ℝ) + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hT : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hZ : Tendsto (fun r : ℝ => 3 * Real.exp (-r) / (2*Real.pi)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (hT.const_mul 3).div_const (2*Real.pi)
  obtain ⟨T,hTbound⟩ := eventually_atTop.mp (hZ.eventually (isOpen_Iio.mem_nhds hc))
  obtain ⟨D,hD⟩ : BddAbove ((fun γ : Γ => dist (γ • o) UpperHalfPlane.I) '' (s : Set Γ)) :=
    (s.finite_toSet.image _).bddAbove
  refine ⟨max T (Real.log 2) + D,fun z hz => ?_⟩
  have hEach (γ : Γ) (hγ : γ ∈ s) : planarGreenRadial (dist z (γ • o)) ≤ c := by
    have hR : dist (γ • o) UpperHalfPlane.I ≤ D := hD ⟨γ,hγ,rfl⟩
    have htri := dist_triangle z (γ • o) UpperHalfPlane.I
    have hlow : max T (Real.log 2) ≤ dist z (γ • o) := by linarith only [hz,hR,htri]
    exact ((planarGreenRadial_exp_bounds ((le_max_right _ _).trans hlow)).2).trans
      (hTbound _ ((le_max_left _ _).trans hlow)).le
  calc
    _ ≤ ∑ _γ ∈ s, c := Finset.sum_le_sum hEach
    _ = (s.card : ℝ)*c := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ e := by
      dsimp [c]
      have hP : 0 < (s.card : ℝ)+1 := by positivity
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hP).mpr
      nlinarith only [he]

private theorem original_orbit_smul_injective
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (o : ℍ) :
    Function.Injective (fun g : Γ => g • o) := by
  intro g h hEq
  have hAct : (h⁻¹*g) • o = o := by
    rw [mul_smul,show g • o = h • o from hEq,inv_smul_smul]
  have hG := IsCancelSMul.eq_one_of_smul hAct
  simpa [mul_assoc] using congrArg (fun k : Γ => h*k) hG

private theorem orbital_finite_green_sum_minus_kernel_bounded_near_pole
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o a : ℍ) (ha : OrbitSurface.projection Γ a = OrbitSurface.projection Γ o)
    (s : Finset Γ) (v : OrbitSurface Γ → ℝ)
    (hNorm : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
      |v q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a,
      (∑ γ ∈ s, planarGreenRadial (dist z (γ • o))) - v (OrbitSurface.projection Γ z) ≤ C := by
  classical
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ o a).mp ha.symm
  let w (I : Finset Γ) (z : ℍ) := ∑ γ ∈ I, planarGreenRadial (dist z (γ • o))
  have hContTerm (γ : Γ) (hγ : γ ∈ s.erase g) :
      ContinuousAt (fun z : ℍ => planarGreenRadial (dist z (γ • o))) a := by
    have hn : a ≠ γ • o := by
      intro he
      exact (Finset.mem_erase.mp hγ).1 (original_orbit_smul_injective Γ o (he.symm.trans hg.symm))
    have hComp : ContinuousAt (actualPlaneGreenLift (γ • o) ∘ UpperHalfPlane.coe) a :=
      (actualPlaneGreenLift_harmonicAt (γ • o) a hn).1.continuousAt.comp
        UpperHalfPlane.continuous_coe.continuousAt
    rw [show actualPlaneGreenLift (γ • o) ∘ UpperHalfPlane.coe =
      (fun z : ℍ => planarGreenRadial (dist z (γ • o))) from
        funext fun z => actualPlaneGreenLift_coe (γ • o) z] at hComp
    exact hComp
  have hContSum (J : Finset Γ) (hJ : J ⊆ s.erase g) : ContinuousAt (w J) a := by
    induction J using Finset.induction_on with
    | empty =>
      have hEmpty : w (∅ : Finset Γ) = (fun _ : ℍ => (0 : ℝ)) :=
        funext fun _ => Finset.sum_empty
      rw [hEmpty]
      exact continuousAt_const
    | @insert γ t hγ ih =>
      have hFun : w (insert γ t) =
          fun z => planarGreenRadial (dist z (γ • o)) + w t z := by
        funext z
        simp only [w,Finset.sum_insert hγ]
      rw [hFun]
      exact (hContTerm γ (hJ (Finset.mem_insert_self _ _))).add (ih ((Finset.subset_insert _ _).trans hJ))
  have hCont := hContSum (s.erase g) (Subset.rfl)
  let B := w (s.erase g) a + 1
  have hB : ∀ᶠ z in 𝓝[≠] a, w (s.erase g) z ≤ B := by
    have hB' : w (s.erase g) a < B := lt_add_of_pos_right _ zero_lt_one
    have hE : ∀ᶠ z in 𝓝 a, w (s.erase g) z < B := hCont.eventually (isOpen_Iio.mem_nhds hB')
    exact (hE.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hNormAt : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ a),
      |v q - actualGreenLogPole Γ (OrbitSurface.projection Γ a) q| ≤ C := by rwa [ha]
  obtain ⟨C,hC⟩ := original_lift_normalized_pole_bound Γ a v hNormAt
  let d := (2*Real.pi)⁻¹ * Real.log (2*Real.cosh 1)
  have hVtend : Tendsto (v ∘ OrbitSurface.projection Γ) (𝓝[≠] a) atTop :=
    (actual_green_field_tendsto_of_normalized_pole Γ (OrbitSurface.projection Γ a) v hNormAt).comp
      (original_projection_punctured_tendsto Γ a)
  by_cases hgs : g ∈ s
  · refine ⟨d+C+B,?_⟩
    filter_upwards [hB,hC,self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds a (by norm_num : (0 : ℝ) < 1))] with z hzB hzC hza hzr
    have hTerm := planarGreenRadial_upper_log_remainder
      (dist_pos.mpr (show z ≠ a from hza)) (show dist z a ≤ 1 from hzr.le)
    have hS := Finset.sum_erase_add s (fun γ => planarGreenRadial (dist z (γ • o))) hgs
    rw [hg] at hS
    change w (s.erase g) z + planarGreenRadial (dist z a) = _ at hS
    rw [← hS]
    have hl := (neg_le_neg hzC).trans (neg_abs_le _)
    dsimp [d]
    linarith only [hTerm,hzB,hl]
  · refine ⟨B,?_⟩
    filter_upwards [hB,hVtend.eventually_gt_atTop 0] with z hzB hzV
    have hS : s.erase g = s := Finset.erase_eq_of_notMem hgs
    rw [hS] at hzB
    change 0 < v (OrbitSurface.projection Γ z) at hzV
    change w s z - v (OrbitSurface.projection Γ z) ≤ B
    linarith only [hzB,hzV]

/-- Every finite sum of the explicit actual plane Green terms lies below
a nonnegative harmonic field on the original quotient with the normalized
logarithmic pole. The comparison runs on the genuine universal cover. -/
theorem original_orbital_green_finite_sum_le_of_normalized_pole
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o z : ℍ) (hz : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ o)
    (v : OrbitSurface Γ → ℝ)
    (hV : ∀ q ≠ OrbitSurface.projection Γ o, 0 ≤ v q)
    (hVH : ∀ w : ℍ, OrbitSurface.projection Γ w ≠ OrbitSurface.projection Γ o →
      HarmonicAt (realComplexLift Γ v) (w : ℂ))
    (hNorm : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
      |v q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C)
    (s : Finset Γ) : (∑ γ ∈ s, planarGreenRadial (dist z (γ • o))) ≤ v (OrbitSurface.projection Γ z) := by
  classical
  by_contra! hBad
  let π := OrbitSurface.projection Γ
  let P (q : ℍ) := ∑ γ ∈ s, planarGreenRadial (dist q (γ • o))
  let O : Set ℍ := π ⁻¹' ({π o} : Set (OrbitSurface Γ))ᶜ
  obtain ⟨ε,hε,hGap⟩ := exists_pos_mul_lt (sub_pos.mpr hBad) (v (π z))
  let d (q : ℍ) := P q - (1+ε) * v (π q)
  have dz : 0 < d z := by
    change v (π z)*ε < P z - v (π z) at hGap
    dsimp [d]
    linarith only [hGap]
  let δ := d z / 2
  have hδ : 0 < δ := half_pos dz
  let D : Set ℍ := {q ∈ O | δ < d q}
  let F (q : ℂ) := (∑ γ ∈ s, actualPlaneGreenLift (γ • o) q) - (1+ε)*realComplexLift Γ v q
  have hEq (q : ℍ) : F (q : ℂ) = d q := by
    simp only [F,d,P,actualPlaneGreenLift_coe,realComplexLift_projection,π]
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)
  have hF (q : ℍ) (hq : q ∈ O) : HarmonicAt F (q : ℂ) := by
    have hSum (t : Finset Γ) : HarmonicAt (fun w : ℂ => ∑ γ ∈ t, actualPlaneGreenLift (γ • o) w) (q : ℂ) := by
      induction t using Finset.induction_on with
      | empty =>
        have hEmpty : (fun w : ℂ => ∑ γ ∈ (∅ : Finset Γ), actualPlaneGreenLift (γ • o) w) =
            (fun _ : ℂ => (0 : ℝ)) := funext fun _ => Finset.sum_empty
        rw [hEmpty]
        exact harmonicAt_const _
      | @insert γ u hγ hInd =>
        have hne : q ≠ γ • o := by
          intro he
          exact hq (he ▸ OrbitSurface.projection_smul Γ γ o)
        have he : (fun w : ℂ => ∑ g ∈ insert γ u, actualPlaneGreenLift (g • o) w) =
            actualPlaneGreenLift (γ • o) +
              (fun w : ℂ => ∑ g ∈ u, actualPlaneGreenLift (g • o) w) := by
          funext w
          simp only [Finset.sum_insert hγ,Pi.add_apply]
        rw [he]
        exact (actualPlaneGreenLift_harmonicAt (γ • o) q hne).add hInd
    exact (hSum s).sub ((hVH q hq).const_smul (c := 1+ε))
  have hd : ContinuousOn d O := by
    intro q hq
    have h := (hF q hq).1.continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
    change ContinuousAt ((fun w : ℂ => F w) ∘ UpperHalfPlane.coe) q at h
    rw [show (fun w : ℂ => F w) ∘ UpperHalfPlane.coe = d from funext hEq] at h
    exact h.continuousWithinAt
  have hD : IsOpen D := hd.isOpen_inter_preimage hO isOpen_Ioi
  have hzD : z ∈ D := ⟨hz,half_lt_self dz⟩
  have hNear (p : ℍ) (hp : p ∉ O) : ∀ᶠ q in 𝓝[≠] p, d q ≤ 0 := by
    have hpEq : π p = π o := by by_contra hn; exact hp hn
    obtain ⟨M,hM⟩ := orbital_finite_green_sum_minus_kernel_bounded_near_pole Γ o p hpEq s v hNorm
    have hNormAt : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (π p),
        |v q - actualGreenLogPole Γ (π p) q| ≤ C := by rwa [hpEq]
    have hPole : Tendsto (v ∘ π) (𝓝[≠] p) atTop :=
      (actual_green_field_tendsto_of_normalized_pole Γ _ v hNormAt).comp
        (original_projection_punctured_tendsto Γ p)
    filter_upwards [hM,hPole.eventually_gt_atTop (M/ε)] with q hq hq'
    change P q - v (π q) ≤ M at hq
    change M/ε < v (π q) at hq'
    rw [div_lt_iff₀ hε] at hq'
    dsimp [d]
    linarith only [hq,hq']
  have hClO : closure D ⊆ O := by
    intro p hp
    by_contra hn
    have hN := hNear p hn
    rw [eventually_nhdsWithin_iff] at hN
    obtain ⟨q,hq,hqD⟩ := mem_closure_iff_nhds.mp hp _ hN
    have hqp : q ≠ p := fun he => hn (he ▸ hqD.1)
    exact hδ.not_ge (hqD.2.le.trans (hq hqp))
  obtain ⟨R,hR⟩ := orbital_finite_green_sum_small_far Γ o s δ hδ
  have hDC : IsCompact (closure D) := by
    apply (isCompact_closedBall UpperHalfPlane.I R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro q hq
    by_contra hn
    have hQ : δ < d q := hq.2
    have hVal : d q ≤ P q :=
      sub_le_self _ (mul_nonneg (by positivity) (hV (π q) hq.1))
    exact hQ.not_ge (hVal.trans (hR q (lt_of_not_ge hn).le))
  have hDCont : ContinuousOn d (closure D) := hd.mono hClO
  obtain ⟨p,hp,hMax⟩ := hDC.exists_isMaxOn ⟨z,subset_closure hzD⟩ hDCont
  have hpδ : δ < d p := hzD.2.trans_le (hMax (subset_closure hzD))
  let M := closure D ∩ d ⁻¹' {d p}
  have hpM : p ∈ M := ⟨hp,rfl⟩
  have hMC : IsClosed M := hDCont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hMD : M ⊆ D := fun q hq => ⟨hClO hq.1,hq.2.symm ▸ hpδ⟩
  have hMO : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hqD := hMD hq
    have hQ : d q = d p := hq.2
    have hLm : IsLocalMax d q := by
      filter_upwards [hD.mem_nhds hqD] with w hw
      exact (hMax (subset_closure hw)).trans_eq hQ.symm
    have hLC : IsLocalMax F (q : ℂ) := by
      change ∀ᶠ w : ℂ in 𝓝 (q : ℂ), F w ≤ F (q : ℂ)
      rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq q,Filter.eventually_map]
      have h : ∀ᶠ w : ℍ in 𝓝 q, d w ≤ d q := hLm
      simpa only [hEq] using h
    have hConst := WP.External.V5Classical.harmonic_eventually_eq_of_isLocalMax (hF q hqD.1) hLC
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq q,Filter.eventually_map] at hConst
    filter_upwards [hD.mem_nhds hqD,hConst] with w hw he
    refine ⟨subset_closure hw,?_⟩
    change d w = d p
    simpa only [hEq,hQ] using he
  have hU := (show IsClopen M from ⟨hMC,hMO⟩).eq_univ ⟨p,hpM⟩
  have hoM : o ∈ M := hU.symm ▸ mem_univ o
  exact (hClO hoM.1) rfl

/-- The original Poincaré series in the finite-density implication of
Corollary 20.3 is summable once the same normalized Green field exists. -/
theorem actual_poincare_summable_of_normalized_green
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o z : ℍ) (hz : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ o)
    (v : OrbitSurface Γ → ℝ)
    (hV : ∀ q ≠ OrbitSurface.projection Γ o, 0 ≤ v q)
    (hVH : ∀ w : ℍ, OrbitSurface.projection Γ w ≠ OrbitSurface.projection Γ o →
      HarmonicAt (realComplexLift Γ v) (w : ℂ))
    (hNorm : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
      |v q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C) :
    Summable (fun γ : Γ => Real.exp (-dist z ((γ : SL(2,ℝ)) • z))) := by
  apply (actual_orbital_green_summable_iff_poincare Γ z o hz).mp
  apply summable_of_sum_le (c := v (OrbitSurface.projection Γ z))
  · intro γ
    apply (planarGreenRadial_pos (dist_pos.mpr ?_)).le
    intro he
    exact hz (he ▸ OrbitSurface.projection_smul Γ γ o)
  · exact original_orbital_green_finite_sum_le_of_normalized_pole Γ o z hz v hV hVH hNorm

end WP.V5.Local.ConformalWitness.AnchoredHull
