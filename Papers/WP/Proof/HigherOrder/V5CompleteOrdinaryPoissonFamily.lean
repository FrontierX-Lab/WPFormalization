import Papers.WP.Proof.HigherOrder.V5NormalizedMarkedFamily
import Papers.WP.Proof.HigherOrder.V5OriginPoissonAmplitude
import Papers.WP.Proof.HigherOrder.OriginPoissonSourceAnalytic
import Papers.WP.Proof.HigherOrder.OriginPoissonLeading

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining
open scoped Topology

lemma complete_ordinary_poisson_family (P : PsiTheory) (p : ℕ)
    (Ω : Set ℂ) (L : ℕ → ℂ → ℂ) (C B : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L C B) :
    ∃ (S Bc x Q : ℂ → ℂ) (Z : ℂ × ℂ → ℂ) (R rsrc Camp : ℝ),
      OrdinaryOriginPhaseData p S Bc x Q Z R rsrc ∧ 0 < Camp ∧
      (∀ j, AnalyticOnNhd ℂ (originMarkedAmplitude P p j Bc L) (Metric.ball 0 rsrc)) ∧
      (∀ j t, t ∈ Icc (0:ℝ) rsrc → originMarkedAmplitude P p j Bc L t =
        ((extractionB p t*markedCoefficient P p j (inverseY t):ℝ):ℂ)) ∧
      (∀ j, AnalyticOnNhd ℂ (originPoissonAmplitude P p j Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ j v, v ∈ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R →
        ‖originPoissonAmplitude P p j Bc L Z v‖ ≤ Camp*B^j*(j.factorial:ℝ)) ∧
      (∀ᶠ ν : ℝ in 𝓝[≥] (0:ℝ), 0 < ν →
        x ν = (XR (densityY (2*ν)):ℂ) ∧
        poissonLeadingAmplitude P p Bc L Z ν =
          ((extractionB p (XR (densityY (2*ν)))*
            Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))):ℝ):ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ j (h : ℂ) (k : ℕ), h ≠ 0 → ‖(k:ℂ)/h‖ < R →
        WP.coeff (fun z => Complex.exp (h*S z)*originMarkedAmplitude P p j Bc L z) k =
          Complex.exp (h*(S (x ((k:ℂ)/h))-(k:ℂ)/h+(k:ℂ)/h*Complex.log (Q ((k:ℂ)/h))))*
            WP.coeff (fun u => Complex.exp (h*u)*originPoissonAmplitude P p j Bc L Z (u,(k:ℂ)/h)) k) := by
  obtain ⟨hΩ,hcover,hC,hB,hLa,_hL0,hLr,hLb⟩ := hfamily
  obtain ⟨S,hS,hS0,hSd,hSphys⟩ := WP.Analysis.exists_extractionS_origin_complex_phase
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
  have hU : AnalyticAt ℂ (phaseAmplitude Z (fun _ : ℂ => 1)) 0 :=
    WP.Analysis.phaseAmplitude_analyticAt_zero Z q (hZ 0 hp0) hZ0 (hq 0 hp0) hqne heq _ analyticAt_const
  obtain ⟨Bc,ρ,δ,Camp,hρ,hρx,hδ,hCamp,hBc0,hBcp,hampA,hfsA,hfsB,hampR⟩ :=
    origin_poisson_amplitude_family_gevrey_one P p Ω L C B hΩ hcover hC hB hLa hLr hLb
      Z (hZ 0 hp0) hZ0 hU
  obtain ⟨rs,hrs,hSa⟩ := Metric.eventually_nhds_iff.mp hS.eventually_analyticAt
  have hB0a : AnalyticAt ℂ Bc 0 := by
    simpa only [Complex.ofReal_zero] using (hBcp 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩).1
  obtain ⟨rb,hrb,hBa⟩ := Metric.eventually_nhds_iff.mp hB0a.eventually_analyticAt
  have hSreal : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S t = (extractionS t:ℂ) := by
    filter_upwards [hSphys] with t ht ht0
    exact (ht ht0).1
  obtain ⟨rt,hrt,hSr⟩ := Metric.eventually_nhds_iff.mp hSreal
  let rsrc : ℝ := min ρ (min rs (min rb rt))/2
  let R : ℝ := min Rc δ
  have hrsrc : 0 < rsrc := half_pos (lt_min hρ (lt_min hrs (lt_min hrb hrt)))
  have hsrcρ : rsrc < ρ := (half_lt_self (lt_min hρ (lt_min hrs (lt_min hrb hrt)))).trans_le (min_le_left _ _)
  have hsrcs : rsrc < rs := (half_lt_self (lt_min hρ (lt_min hrs (lt_min hrb hrt)))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hsrcb : rsrc < rb := (half_lt_self (lt_min hρ (lt_min hrs (lt_min hrb hrt)))).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsrct : rsrc < rt := (half_lt_self (lt_min hρ (lt_min hrs (lt_min hrb hrt)))).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hR : 0 < R := lt_min hRc hδ
  have hRRc : R ≤ Rc := min_le_left _ _
  have hRδ : R ≤ δ := min_le_right _ _
  have hqphase : AnalyticOnNhd ℂ (fun v : ℂ × ℂ => phaseQuotient Z v.1 v.2)
      (Metric.ball 0 R ×ˢ Metric.ball 0 R) := by
    intro v hv
    have hvc : v ∈ Metric.ball (0:ℂ) Rc ×ˢ Metric.ball (0:ℂ) Rc :=
      Set.prod_mono (Metric.ball_subset_ball hRRc) (Metric.ball_subset_ball hRRc) hv
    apply (hq v hvc).congr
    filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hvc] with w hw
    exact (hdata w.1 w.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hw.1)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hw.2)).1.symm
  have hordinary : OrdinaryOriginPhaseData p S Bc x Q Z R rsrc := by
    refine ⟨hR,hrsrc,hsrcρ.trans hρx,?_,?_,hx.mono (Metric.ball_subset_ball hRRc),
      hQ.mono (Metric.ball_subset_ball hRRc),
      hZ.mono (Set.prod_mono (Metric.ball_subset_ball hRRc) (Metric.ball_subset_ball hRRc)),hqphase,
      hS0,hSd,hBc0,hx0,by simpa only [hSd] using hxd,by simpa only [hSd] using hQ0,?_,?_,?_⟩
    · intro z hz
      exact hSa ((show dist z 0 < rsrc by exact hz).trans hsrcs)
    · intro z hz
      exact hBa ((show dist z 0 < rsrc by exact hz).trans hsrcb)
    · intro t ht
      refine ⟨hSr (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans hsrct) ht.1,?_⟩
      exact (hBcp t ⟨ht.1,ht.2.trans (hsrcρ.trans hρx)⟩).2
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
  have hsaddle : ∀ᶠ ν : ℂ in 𝓝 0, x ν*deriv S (x ν) = ν := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hRc] with ν hν
    exact (haxes ν (by simpa only [Metric.mem_ball,dist_zero_right] using hν)).1
  have hEuler : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → (t:ℂ)*deriv S t = (Psi t:ℂ) := by
    filter_upwards [hSphys] with t ht ht0
    exact (ht ht0).2
  have hxn : AnalyticAt ℂ x 0 := hx 0 (Metric.mem_ball_self hRc)
  have hsdn : deriv S 0 ≠ 0 := by rw [hSd];norm_num
  have hmatch := WP.Analysis.origin_saddle_matches_densityY S x hS hsdn hxn hx0 hsaddle hEuler
  have hlead := originPoissonFamily_leading_diagonal_germ P p Bc L S x Q Z Rc ρ hRc hρ hS hsdn hxn hx0 hZ
    (fun ν hν => ⟨(haxes ν hν).1,(haxes ν hν).2.2⟩)
    (by
      intro u ν hu hν
      obtain ⟨he,hne,hZu,hph⟩ := hdata u ν hu hν
      exact ⟨by rwa [he],by simpa only [he] using hph⟩) hEuler hampR
  have hlead0 : poissonLeadingAmplitude P p Bc L Z 0 = 1 := by
    change originPoissonAmplitude P p 0 Bc L Z (0,0) = 1
    have hz := originPoissonAmplitude_at_origin P p 0 Bc L Z hBc0
      (by simpa only [Complex.ofReal_zero,markedCoefficient_zero,Complex.ofReal_one] using
        hLr 0 0 ⟨le_rfl,y₀_pos.le⟩) hZ0 (by
          rw [(hdata 0 0 (by simpa only [norm_zero] using hRc) (by simpa only [norm_zero] using hRc)).1]
          exact hqne)
    simpa only [markedCoefficient_zero,Complex.ofReal_one,Prod.zero_eq_mk] using hz
  refine ⟨S,Bc,x,Q,Z,R,rsrc,Camp,hordinary,hCamp,?_,?_,?_,?_,?_,hlead0,?_⟩
  · intro j
    exact (hampA j).mono (Metric.ball_subset_ball hsrcρ.le)
  · intro j t ht
    exact hampR j t ⟨ht.1,ht.2.trans hsrcρ.le⟩
  · intro j
    exact (hfsA j).mono (Set.prod_mono (Metric.ball_subset_ball hRδ) (Metric.ball_subset_ball hRδ))
  · intro j v hv
    exact hfsB j v (Set.prod_mono (Metric.ball_subset_ball hRδ) (Metric.ball_subset_ball hRδ) hv)
  · filter_upwards [hmatch,hlead] with ν hm hl hν
    exact ⟨hm,by simpa only [poissonLeadingAmplitude,poissonFamilyCoefficient_zero] using hl hν⟩
  · intro j h k hh hν
    have hH : AnalyticAt ℂ (originMarkedAmplitude P p j Bc L) 0 := hampA j 0 (Metric.mem_ball_self hρ)
    exact WP.Analysis.poisson_phase_coefficient_identity S x Q Z q Rc hRc hS hq hdata
      (originMarkedAmplitude P p j Bc L) hH h k hh (hν.trans_le hRRc)

end WP.HigherOrder.V5
