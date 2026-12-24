import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformLiteralCutoffChart
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ExponentialSublevelMass
import Papers.WP.Proof.Geometry.NativePrimitiveCount.BallPacking
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Common finite original marked partial sums control the exponentially
decaying Green tails even at the parabolic endpoint. -/

noncomputable section
set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped NNReal UpperHalfPlane MatrixGroups Topology
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Spectral.FunnelWaistBorel WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private theorem uniform_marked_one_ball_movers (o : ℍ) (R : ℝ) :
    ∃ W : Finset (FreeGroup Bool), ∀ s : ℝ≥0, ∀ j : FreeGroup Bool,
      dist o (wordMatrix (s : ℝ) j • o) ≤ R → j ∈ W := by
  classical
  let K := closedBall o (max R 0)
  let W : Set (FreeGroup Bool) := {g | ∃ w ≥ 2, ∃ z ∈ K, sourceHom w g • z ∈ K}
  have hW : W.Finite := normalized_pair_finite_compact_movers_at_endpoint K
    (isCompact_closedBall _ _)
  refine ⟨hW.toFinset,?_⟩
  intro s j h
  apply hW.mem_toFinset.mpr
  refine ⟨sourceParameter s,sourceParameter_le s,o,mem_closedBall_self (le_max_right _ _),?_⟩
  change wordMatrix (s : ℝ) j • o ∈ K
  apply mem_closedBall.mpr
  rw [dist_comm]
  exact h.trans (le_max_left _ _)

/-- The physical marked orbit packing constant is locally uniform at
every original waist, including pinching. -/
theorem locally_uniform_marked_displacement_exponential_mass (p : ℝ≥0)
    (o : ℍ) (a : ℝ) (ha : 1 < a) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ p ∈ U ∧ ∃ C > (0 : ℝ), ∀ s ∈ U,
      Summable (fun j : FreeGroup Bool =>
        Real.exp (-a * dist o (wordMatrix (s : ℝ) j • o))) ∧
      (∑' j : FreeGroup Bool, Real.exp (-a * dist o (wordMatrix (s : ℝ) j • o))) ≤ C := by
  obtain ⟨r,hr,hNear⟩ := exists_uniform_literal_cutoff_chart p o
  let B : Set ℝ≥0 := {s | InjOn (OrbitSurface.projection (sourceGroup s)) (closedBall o r)}
  have hB : B ∈ 𝓝 p := hNear.mono fun s hs => hs.1
  obtain ⟨U,hU,hOpen,hp⟩ := _root_.mem_nhds_iff.mp hB
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let D := Real.exp ρ / (Real.cosh ρ - 1)
  have hD : 0 < D := div_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_cosh.mpr hρ.ne'))
  let C := D * Real.exp 1 / (1 - Real.exp (1 - a))
  have hC : 0 < C := div_pos (mul_pos hD (Real.exp_pos _))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨U,hOpen,hp,C,hC,?_⟩
  intro s hs
  let Γ := sourceGroup s
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
  let P := OrbitSurface.projection Γ
  have hInj : InjOn P (closedBall o r) := hU hs
  have hSep (g : Γ) (hg : g ≠ 1) : 2 * ρ ≤ dist o ((g : SL(2, ℝ)) • o) := by
    change 2 * ρ ≤ dist o (g • o)
    by_contra hn
    have hG : g • o ∈ closedBall o r := by
      apply mem_closedBall.mpr
      rw [dist_comm]
      dsimp only [ρ] at hn
      linarith
    have he : g • o = o := hInj hG (mem_closedBall_self hr.le)
      (OrbitSurface.projection_smul Γ g o)
    exact hg (IsCancelSMul.eq_one_of_smul he)
  obtain ⟨hS,hSum⟩ := exponential_mass_of_sublevel_count (fun g : Γ => dist o (g • o))
    (fun _ => dist_nonneg) D a ha (fun R hR =>
      ⟨FreeLoops.finite_bounded_deck_displacement Γ o R,
        FreeLoops.bounded_deck_displacement_card Γ o ρ R hρ hR.le hSep⟩)
  let e := originalWordEquiv s
  refine ⟨e.toEquiv.summable_iff.mpr hS,?_⟩
  exact (e.toEquiv.tsum_eq (fun g : Γ => Real.exp (-a * dist o (g • o)))).le.trans hSum

/-- Joint continuity of the true marked deck sum for every continuous,
exponentially decaying radial profile on the physical nonnegative ray. -/
theorem continuous_marked_exponential_green_profile (G : ℝ → ℂ)
    (hG : ContinuousOn G (Ici 0)) (b T C : ℝ) (hb : 1 < b)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hDecay : ∀ d ≥ T, ‖G d‖ ≤ C * Real.exp (-b * d)) :
    Continuous (fun p : ℝ≥0 × (ℍ × ℍ) => ∑' j : FreeGroup Bool,
      G (dist p.2.1 (wordMatrix (p.1 : ℝ) j • p.2.2))) := by
  classical
  let a := (1 + b) / 2
  have ha : 1 < a := by dsimp only [a]; linarith
  have hab : 0 < b - a := by dsimp only [a]; linarith
  let o := UpperHalfPlane.I
  let D (s : ℝ≥0) (j : FreeGroup Bool) := dist o (wordMatrix (s : ℝ) j • o)
  let term (j : FreeGroup Bool) (p : ℝ≥0 × (ℍ × ℍ)) :=
    G (dist p.2.1 (wordMatrix (p.1 : ℝ) j • p.2.2))
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨U,hU,hp,M,hM,hMass⟩ :=
    locally_uniform_marked_displacement_exponential_mass p.1 o a ha
  let R := max (dist p.2.1 o) (dist p.2.2 o) + 1
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg ((dist_nonneg : 0 ≤ dist p.2.1 o).trans (le_max_left _ _)) zero_le_one
  let K := U ×ˢ (closedBall o R ×ˢ closedBall o R)
  have hNear : K ∈ 𝓝 p := by
    have h1 : p.2.1 ∈ ball o R := mem_ball.mpr ((le_max_left _ _).trans_lt (lt_add_one _))
    have h2 : p.2.2 ∈ ball o R := mem_ball.mpr ((le_max_right _ _).trans_lt (lt_add_one _))
    exact mem_of_superset ((hU.prod (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨hp,h1,h2⟩)
      (Set.prod_mono subset_rfl (Set.prod_mono ball_subset_closedBall ball_subset_closedBall))
  choose W hW using fun n : ℕ => uniform_marked_one_ball_movers o ((n : ℝ) + 2 * R + T)
  let B := C * Real.exp (b * (2 * R))
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hBound (p' : ℝ≥0 × (ℍ × ℍ)) (hp' : p' ∈ K) (n : ℕ)
      (j : FreeGroup Bool) (hj : j ∉ W n) :
      ‖term j p'‖ ≤ (B * Real.exp (-(b - a) * (n : ℝ))) * Real.exp (-a * D p'.1 j) := by
    let g := wordMatrix (p'.1 : ℝ) j
    let r := dist p'.2.1 (g • p'.2.2)
    have hD : D p'.1 j ≤ r + 2 * R := by
      have h1 := dist_triangle o p'.2.1 (g • o)
      have h2 := dist_triangle p'.2.1 (g • p'.2.2) (g • o)
      have h3 := (isometry_smul ℍ g).dist_eq p'.2.2 o
      have hL : dist o p'.2.1 ≤ R := by rw [dist_comm]; exact hp'.2.1
      have hR' : dist p'.2.2 o ≤ R := hp'.2.2
      change dist o (g • o) ≤ _
      linarith only [h1,h2,h3,hL,hR']
    have hFar : (n : ℝ) + 2 * R + T < D p'.1 j :=
      lt_of_not_ge fun h => hj (hW n p'.1 j h)
    have hT' : T ≤ r := by linarith only [hD,hFar,(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have hDn : (n : ℝ) ≤ D p'.1 j := by linarith only [hFar,hR,hT]
    change ‖G r‖ ≤ _
    calc
      _ ≤ C * Real.exp (-b * r) := hDecay r hT'
      _ ≤ C * Real.exp (b * (2*R) - b * D p'.1 j) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        have h := mul_nonneg (sub_nonneg.mpr hD) (zero_lt_one.trans hb).le
        nlinarith only [h]
      _ ≤ C * Real.exp (b * (2*R) - (b - a) * (n : ℝ) - a * D p'.1 j) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        have h := mul_nonneg (sub_nonneg.mpr hDn) hab.le
        nlinarith only [h]
      _ = _ := by
        dsimp only [B]
        rw [show b * (2*R) - (b-a)*(n : ℝ) - a * D p'.1 j =
          b * (2*R) + (-(b-a)*(n : ℝ)) + (-a*D p'.1 j) by ring,
          Real.exp_add,Real.exp_add]
        ring
  have hSumm (p' : ℝ≥0 × (ℍ × ℍ)) (hp' : p' ∈ K) :
      Summable (fun j => ‖term j p'‖) := by
    let c (j : FreeGroup Bool) := if j ∈ W 0 then ‖term j p'‖ else 0
    have hFin : (Function.support c).Finite :=
      (W 0).finite_toSet.subset (fun j hj => by
        by_contra h
        exact hj (ite_eq_right h))
    have hM' := ((hMass p'.1 hp'.1).1.mul_left (B * Real.exp (-(b-a) * (0 : ℕ))))
    apply ((summable_of_hasFiniteSupport hFin).add hM').of_nonneg_of_le (fun j => norm_nonneg _)
    intro j
    change ‖term j p'‖ ≤ c j + (B * Real.exp (-(b-a) * ((0 : ℕ) : ℝ))) *
      Real.exp (-a * D p'.1 j)
    by_cases hj : j ∈ W 0
    · rw [show c j = _ from ite_eq_left hj]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show c j = 0 from ite_eq_right hj,zero_add]
      exact hBound p' hp' 0 j hj
  have hUConv : TendstoUniformlyOn (fun n p' => ∑ j ∈ W n, term j p')
      (fun p' => ∑' j, term j p') atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hInf : Tendsto (fun n : ℕ => (B * M) * Real.exp (-(b-a) * (n : ℝ)))
        atTop (𝓝 0) := by
      have hNeg : Tendsto (fun n : ℕ => -(b-a) * (n : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hab) tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply,mul_zero] using
        (Real.tendsto_exp_atBot.comp hNeg).const_mul (B*M)
    filter_upwards [hInf.eventually (Iio_mem_nhds hε)] with n hn
    intro p' hp'
    let J : Set (FreeGroup Bool) := (↑(W n))ᶜ
    have hS := (hSumm p' hp').of_norm
    have hTail : (∑' j, term j p') - (∑ j ∈ W n, term j p') = ∑' j : J, term j p' := by
      rw [← hS.sum_add_tsum_compl (s := W n),add_sub_cancel_left]
    rw [dist_eq_norm,hTail]
    have hZ := ((hMass p'.1 hp'.1).1.subtype {j | j ∉ W n}).mul_left
      (B * Real.exp (-(b-a) * (n : ℝ)))
    have hNonneg : 0 ≤ B * Real.exp (-(b-a) * (n : ℝ)) := mul_nonneg hB (Real.exp_pos _).le
    calc
      _ ≤ ∑' j : J, ‖term j p'‖ :=
        norm_tsum_le_tsum_norm ((hSumm p' hp').subtype _)
      _ ≤ ∑' j : J, (B * Real.exp (-(b-a) * (n : ℝ))) *
          Real.exp (-a * D p'.1 j) :=
        ((hSumm p' hp').subtype _).tsum_le_tsum (fun j => hBound p' hp' n j j.property) hZ
      _ ≤ (B * M) * Real.exp (-(b-a) * (n : ℝ)) := by
        rw [tsum_mul_left]
        have hh := ((hMass p'.1 hp'.1).1.tsum_subtype_le
          (fun j => Real.exp (-a * D p'.1 j)) {j | j ∉ W n}
          (fun _ => (Real.exp_pos _).le)).trans (hMass p'.1 hp'.1).2
        calc
          _ ≤ (B * Real.exp (-(b-a) * (n : ℝ))) * M := mul_le_mul_of_nonneg_left hh hNonneg
          _ = _ := by ring
      _ < ε := hn
  have hTerm (n : ℕ) : Continuous (fun p' : ℝ≥0 × (ℍ × ℍ) => ∑ j ∈ W n, term j p') := by
    apply continuous_finsetSum
    intro j _
    apply hG.comp_continuous ?_ (fun _ => dist_nonneg)
    exact (continuous_fst.comp continuous_snd).dist
      (((wordMatrix_continuous j).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_snd.comp continuous_snd))
  exact (hUConv.continuousOn (Frequently.of_forall fun n => (hTerm n).continuousOn)
    p (mem_of_mem_nhds hNear)).continuousAt hNear

/-- The jointly moving Green sum remains continuous after pairing on
both fixed physical compact supports with the true product area. -/
theorem continuous_marked_exponential_green_profile_pair (G : ℝ → ℂ)
    (hG : ContinuousOn G (Ici 0)) (b T C : ℝ) (hb : 1 < b)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hDecay : ∀ d ≥ T, ‖G d‖ ≤ C * Real.exp (-b * d))
    (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L)
    (v u : ℍ → ℂ) (hv : Continuous v) (hu : Continuous u) :
    Continuous (fun s : ℝ≥0 => ∫ p in K ×ˢ L, star (v p.1) *
      ((∑' j : FreeGroup Bool, G (dist p.1 (wordMatrix (s : ℝ) j • p.2))) * u p.2)
      ∂(Measure.prod volume volume)) := by
  have hKernel := continuous_marked_exponential_green_profile G hG b T C hb hT hC hDecay
  have hV : Continuous (fun p : ℝ≥0 × (ℍ × ℍ) => star (v p.2.1)) :=
    Complex.continuous_conj.comp (hv.comp (continuous_fst.comp continuous_snd))
  have hU : Continuous (fun p : ℝ≥0 × (ℍ × ℍ) => u p.2.2) :=
    hu.comp (continuous_snd.comp continuous_snd)
  exact continuous_parametric_integral_of_continuous
    (μ := Measure.prod volume volume) (hV.mul (hKernel.mul hU)) (hK.prod hL)

end WP.V5.Spectral.SchulzeExact
