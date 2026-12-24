import Papers.WP.Proof.HigherOrder.V5GivenSourceOriginAmplitudes
import Papers.WP.Proof.HigherOrder.V5OriginPoissonAmplitude
import Papers.WP.Proof.HigherOrder.OriginPoissonLeading
import Papers.WP.Proof.HigherOrder.OriginPoissonSourceAnalytic

set_option maxHeartbeats 2000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- The Poisson maps are constructed for the already selected global source.
The same source radius lies inside U and contains every Z(u,nu). -/
lemma given_source_poisson_coordinates (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (C B : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L C B)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) :
    ∃ (x Q : ℂ → ℂ) (Z : ℂ × ℂ → ℂ) (R ρ Camp : ℝ),
      OrdinaryOriginPhaseData p S Bc x Q Z R ρ ∧ 0 < Camp ∧
      Metric.closedBall (0:ℂ) ρ ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → Yc z = PositiveConvolution.planarInverse P z) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R → ‖Z (u,ν)‖ < ρ) ∧
      (∀ j, AnalyticOnNhd ℂ (originMarkedAmplitude P p j Bc L) (Metric.ball 0 ρ)) ∧
      (∀ j t, t ∈ Icc (0:ℝ) ρ → originMarkedAmplitude P p j Bc L t =
        ((extractionB p t*markedCoefficient P p j (inverseY t):ℝ):ℂ)) ∧
      (∀ j, AnalyticOnNhd ℂ (originPoissonAmplitude P p j Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ j v, v ∈ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R →
        ‖originPoissonAmplitude P p j Bc L Z v‖ ≤ Camp*B^j*(j.factorial:ℝ)) ∧
      (∀ᶠ ν : ℝ in 𝓝[≥] (0:ℝ), x ν = (XR (densityY (2*ν)):ℂ)) ∧
      (∀ᶠ ν : ℝ in 𝓝[≥] (0:ℝ), 0 < ν → poissonLeadingAmplitude P p Bc L Z ν =
        ((extractionB p (XR (densityY (2*ν)))*Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))):ℝ):ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ j (h : ℂ) (k : ℕ), h ≠ 0 → ‖(k:ℂ)/h‖ < R →
        WP.coeff (fun z => Complex.exp (h*S z)*originMarkedAmplitude P p j Bc L z) k =
          Complex.exp (h*(S (x ((k:ℂ)/h))-(k:ℂ)/h+(k:ℂ)/h*Complex.log (Q ((k:ℂ)/h))))*
            WP.coeff (fun u => Complex.exp (h*u)*originPoissonAmplitude P p j Bc L Z (u,(k:ℂ)/h)) k) := by
  obtain ⟨ρ,hρ,hρx,hρU,hYeq,hAmp,hAmpb,hAmpr⟩ :=
    given_source_origin_amplitudes P p Ω U L S Bc Yc C B hfamily hsource
  obtain ⟨_hΩ,_hcover,hC,hB,_hLa,_hL0,hLr,_hLb⟩ := hfamily
  obtain ⟨_hU,_hpre,_hUdisk,hcover,hSa,hBca,_hYa,hS0,hSd,hBc0,_hY0,_hbranch,htrace⟩ := hsource
  have hzero : (0:ℂ) ∈ U := by
    simpa only [Complex.ofReal_zero] using hcover 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  have hS : AnalyticAt ℂ S 0 := hSa 0 hzero
  have hspos : 0 < (deriv S 0).re := by rw [hSd];norm_num
  obtain ⟨Rc,hRc,x,Q,Z,q,hx,hQ,hZ,hq,hx0,hxd,hQ0,hZ0,haxes,hdata⟩ :=
    WP.Analysis.exists_poisson_phase_coordinates S hS hspos
  have hp0 : (0:ℂ × ℂ) ∈ Metric.ball (0:ℂ) Rc ×ˢ Metric.ball (0:ℂ) Rc := by
    constructor <;> simpa only [Metric.mem_ball,dist_zero_right,Prod.fst_zero,Prod.snd_zero,norm_zero] using hRc
  have hqne : q 0 ≠ 0 := (hdata 0 0 (by simpa only [norm_zero] using hRc)
    (by simpa only [norm_zero] using hRc)).2.1
  have heq : ∀ᶠ v : ℂ × ℂ in 𝓝 0, phaseQuotient Z v.1 v.2 = q v := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ × ℂ) hRc] with v hv
    have hn : ‖v‖ < Rc := by simpa only [Metric.mem_ball,dist_zero_right] using hv
    have hm : max ‖v.1‖ ‖v.2‖ < Rc := by simpa only [Prod.norm_def] using hn
    exact (hdata v.1 v.2 ((le_max_left _ _).trans_lt hm) ((le_max_right _ _).trans_lt hm)).1
  have hZu : AnalyticAt ℂ (phaseAmplitude Z (fun _ : ℂ => 1)) 0 :=
    WP.Analysis.phaseAmplitude_analyticAt_zero Z q (hZ 0 hp0) hZ0 (hq 0 hp0) hqne heq _ analyticAt_const
  obtain ⟨δ,Camp,hδ,hCamp,hfam⟩ := WP.Analysis.V5.phaseAmplitude_uniform_gevrey_one_family Z
    (hZ 0 hp0) hZ0 hZu ρ (2*C) B hρ (by positivity)
    (fun j => originMarkedAmplitude P p j Bc L) (fun j z hz =>
      ⟨hAmp j z (by simpa only [Metric.mem_ball,dist_zero_right] using hz),hAmpb j z hz.le⟩)
  have hZn : ∀ᶠ v : ℂ × ℂ in 𝓝 0, ‖Z v‖ < ρ :=
    (hZ 0 hp0).continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw [hZ0,norm_zero];exact hρ))
  obtain ⟨Rz,hRz,hZsmall⟩ := Metric.eventually_nhds_iff.mp hZn
  let R : ℝ := min Rc (min δ Rz)
  have hR : 0 < R := lt_min hRc (lt_min hδ hRz)
  have hRRc : R ≤ Rc := min_le_left _ _
  have hRδ : R ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hRRz : R ≤ Rz := (min_le_right _ _).trans (min_le_right _ _)
  have hZmap (u ν : ℂ) (hu : ‖u‖ < R) (hν : ‖ν‖ < R) : ‖Z (u,ν)‖ < ρ := by
    apply hZsmall
    rw [dist_zero_right,Prod.norm_def]
    exact max_lt (hu.trans_le hRRz) (hν.trans_le hRRz)
  have hqphase : AnalyticOnNhd ℂ (fun v : ℂ × ℂ => phaseQuotient Z v.1 v.2)
      (Metric.ball 0 R ×ˢ Metric.ball 0 R) := by
    intro v hv
    have hvc : v ∈ Metric.ball (0:ℂ) Rc ×ˢ Metric.ball (0:ℂ) Rc :=
      Set.prod_mono (Metric.ball_subset_ball hRRc) (Metric.ball_subset_ball hRRc) hv
    apply (hq v hvc).congr
    filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hvc] with w hw
    exact (hdata w.1 w.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hw.1)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hw.2)).1.symm
  have hordinary : OrdinaryOriginPhaseData p S Bc x Q Z R ρ := by
    refine ⟨hR,hρ,hρx,?_,?_,hx.mono (Metric.ball_subset_ball hRRc),hQ.mono (Metric.ball_subset_ball hRRc),
      hZ.mono (Set.prod_mono (Metric.ball_subset_ball hRRc) (Metric.ball_subset_ball hRRc)),hqphase,
      hS0,hSd,hBc0,hx0,by simpa only [hSd] using hxd,by simpa only [hSd] using hQ0,?_,?_,?_⟩
    · intro z hz
      exact hSa z (hρU (Metric.mem_closedBall.mpr (by
        simpa only [dist_zero_right] using (show ‖z‖ < ρ by simpa only [Metric.mem_ball,dist_zero_right] using hz).le)))
    · intro z hz
      exact hBca z (hρU (Metric.mem_closedBall.mpr (by
        simpa only [dist_zero_right] using (show ‖z‖ < ρ by simpa only [Metric.mem_ball,dist_zero_right] using hz).le)))
    · intro t ht
      exact ⟨(htrace t ⟨ht.1,ht.2.trans hρx⟩).1,(htrace t ⟨ht.1,ht.2.trans hρx⟩).2.1⟩
    · intro ν hν
      have ha := haxes ν (hν.trans_le hRRc)
      have hd : Q ν = deriv S (x ν) := by
        by_cases hn : ν=0
        · subst ν;simpa only [hx0,hSd] using hQ0
        · have hxn : x ν ≠ 0 := by intro he;rw [he,zero_mul] at ha;exact hn ha.1.symm
          rw [ha.2.1 hn]
          exact (div_eq_iff hxn).mpr (by simpa only [mul_comm] using ha.1.symm)
      have hne : Q ν ≠ 0 := by
        by_cases hn : ν=0
        · subst ν;rw [hQ0,hSd];norm_num
        · intro he
          rw [hd] at he
          have hs := ha.1
          rw [he,mul_zero] at hs
          exact hn hs.symm
      exact ⟨ha.1,hd,hne,ha.2.2⟩
    · intro u ν hu hν
      obtain ⟨he,hne,hZu,hph⟩ := hdata u ν (hu.trans_le hRRc) (hν.trans_le hRRc)
      exact ⟨by rw [he];exact hne,by simpa only [he] using hZu,by simpa only [he] using hph⟩
  have hSr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S t = (extractionS t:ℂ) := by
    filter_upwards [eventually_lt_nhds WP.Analysis.xCritical_pos_parameter] with t ht ht0
    exact (htrace t ⟨ht0,ht⟩).1
  have hEuler := WP.Analysis.extractionS_origin_complex_euler S hS hSr
  have hsaddle : ∀ᶠ ν : ℂ in 𝓝 0, x ν*deriv S (x ν) = ν := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hRc] with ν hν
    exact (haxes ν (by simpa only [Metric.mem_ball,dist_zero_right] using hν)).1
  have hxn : AnalyticAt ℂ x 0 := hx 0 (Metric.mem_ball_self hRc)
  have hsdn : deriv S 0 ≠ 0 := by rw [hSd];norm_num
  have hmatch := WP.Analysis.origin_saddle_matches_densityY S x hS hsdn hxn hx0 hsaddle hEuler
  have hlead := originPoissonFamily_leading_diagonal_germ P p Bc L S x Q Z Rc ρ hRc hρ hS hsdn hxn hx0 hZ
    (fun ν hν => ⟨(haxes ν hν).1,(haxes ν hν).2.2⟩)
    (by
      intro u ν hu hν
      obtain ⟨he,hne,hZu,hph⟩ := hdata u ν hu hν
      exact ⟨by rwa [he],by simpa only [he] using hph⟩) hEuler hAmpr
  have hlead0 : poissonLeadingAmplitude P p Bc L Z 0 = 1 := by
    have hz := originPoissonAmplitude_at_origin P p 0 Bc L Z hBc0
      (by simpa only [Complex.ofReal_zero] using hLr 0 0 ⟨le_rfl,y₀_pos.le⟩) hZ0 (by
        rw [(hdata 0 0 (by simpa only [norm_zero] using hRc) (by simpa only [norm_zero] using hRc)).1]
        exact hqne)
    simpa only [poissonLeadingAmplitude,markedCoefficient_zero,Complex.ofReal_one,Prod.zero_eq_mk] using hz
  refine ⟨x,Q,Z,R,ρ,Camp,hordinary,hCamp,hρU,hYeq,hZmap,hAmp,hAmpr,?_,?_,hmatch,?_,hlead0,?_⟩
  · intro j
    exact (hfam j).1.mono (Set.prod_mono (Metric.ball_subset_ball hRδ) (Metric.ball_subset_ball hRδ))
  · intro j v hv
    exact (hfam j).2 v (Set.prod_mono (Metric.ball_subset_ball hRδ) (Metric.ball_subset_ball hRδ) hv)
  · filter_upwards [hlead] with ν hl hν
    simpa only [poissonLeadingAmplitude,poissonFamilyCoefficient_zero] using hl hν
  · intro j h k hh hν
    exact WP.Analysis.poisson_phase_coefficient_identity S x Q Z q Rc hRc hS hq hdata
      (originMarkedAmplitude P p j Bc L) (hAmp j 0 (Metric.mem_ball_self hρ)) h k hh (hν.trans_le hRRc)

end WP.HigherOrder.V5
