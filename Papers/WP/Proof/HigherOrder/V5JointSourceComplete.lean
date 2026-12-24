import Papers.WP.Proof.HigherOrder.V5ActualJointSourceSeed
import Papers.WP.Proof.HigherOrder.V5SourceCommonThresholds
import Papers.WP.Proof.HigherOrder.V5SourceActualCentralCoefficient
import Papers.WP.Proof.HigherOrder.V5SourceScalarConstants

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology BigOperators

lemma one_joint_linear_order_finite_model_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
      (xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
      MarkedGevreyOneFamily P p Ω L Cfe Bfe ∧
      OrdinaryMarkedSourceGerms p Ω U S Bc Yc ∧
      0 < cFE ∧ 0 < κ ∧ κ ≤ cFE ∧ κ*Bfe < 1/2 ∧
      0 < rsrc ∧ OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc ∧
      Metric.closedBall (0 : ℂ) rsrc ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ rsrc → Yc z = PositiveConvolution.planarInverse P z) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R → ‖Z (u,ν)‖ < rsrc) ∧
      0 < ν0 ∧ ν0 < R ∧ 0 < νstar ∧ νstar < ν0 ∧ 0 < d ∧ 4*d ≤ rsrc ∧
      Metric.closedBall (0 : ℂ) (4*d) ⊆ U ∧
      0 < Camp ∧ 0 < Cpo ∧ 0 < Bpo ∧
      (∀ s, AnalyticOnNhd ℂ (originPoissonAmplitude P p s Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ s v, v ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R →
        ‖originPoissonAmplitude P p s Bc L Z v‖ ≤ Camp*Bfe^s*(s.factorial : ℝ)) ∧
      (∀ ν ∈ Icc (0 : ℝ) ν0, xν (ν : ℂ) = (XR (densityY (2*ν)) : ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ ≤ ν0 → 1/2 ≤ ‖poissonLeadingAmplitude P p Bc L Z ν‖) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 → ‖normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j ν‖ ≤ Cpo*Bpo^j*(j.factorial : ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j 0 = (markedCoefficient P p j 0 : ℂ)) ∧
      0 < η ∧ η ≤ νstar/2 ∧ 0 < τ ∧ 0 < a0 ∧ 0 < a ∧ a ≤ a0 ∧
      0 < c ∧ 0 < cPhase ∧ 1 ≤ C ∧ 1 < H ∧
      (∀ x ∈ Ioo (0 : ℝ) xCritical, Psi x < η → x < d/4) ∧
      (∀ x ∈ Ioo (0 : ℝ) xCritical, Psi x ≤ ν0 → (x : ℂ) ∈ Metric.ball 0 rsrc) ∧
      (∀ x ∈ Ioo (0 : ℝ) xCritical, Psi x ≤ νstar → ∀ θ : ℝ,
        (x : ℂ)*Complex.exp ((θ : ℂ)*Complex.I) ∈ U ∧
        (S ((x : ℂ)*Complex.exp ((θ : ℂ)*Complex.I))-S x).re ≤
          -cPhase*x*(1-Real.cos θ)) ∧
      (∀ g : ℕ, Stable g p → H ≤ (complexity g p : ℝ) →
        let h : ℝ := complexity g p
        let J := ⌊κ*h⌋₊
        Bfe*((J : ℝ)+1)/h < 1/2 ∧
        (∀ K : ℕ, (K : ℝ) ≤ cFE*h → ∀ Y ∈ Ico (0 : ℝ) y₀,
          |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
            ∑ s ∈ Finset.range (K+1), markedCoefficient P p s Y/h^s| ≤
              Cfe*Bfe^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
        (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ C/h) ∧
        (∀ k : ℕ, (k : ℝ)/h ≤ ν0 →
          WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
            (markedModel g p 0/Real.pi : ℂ)*
              Complex.exp ((h : ℂ)*(S (xν ((k : ℝ)/h))-(k : ℝ)/h+
                ((k : ℝ)/h : ℂ)*Complex.log (Qν ((k : ℝ)/h))))*
              (h : ℂ)^k/(k.factorial : ℂ)*
              poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) J h k) ∧
        (∀ k K : ℕ, (k : ℝ)/h ≤ ν0 → K < J → (K : ℝ) ≤ h/2 →
          ‖poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) J h k/
              poissonLeadingAmplitude P p Bc L Z ((k : ℝ)/h)-
            ∑ j ∈ Finset.range (K+1), (h : ℂ)⁻¹^j*
              normalizedPoissonFamilyCoefficient (fun s => originPoissonAmplitude P p s Bc L Z)
                j ((k : ℝ)/h)‖ ≤ Cpo*Bpo^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
        AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U ∧
        (∀ x ∈ Ico (0 : ℝ) xCritical,
          sourceFiniteModel g p L S Bc Yc κ x =
            (markedModel g p (inverseY x)/Real.pi*
              realFiniteMarkedFactor P p h J (inverseY x) : ℂ) ∧
          sourceMarkedFunction P g p x = (markedF P g p x : ℂ) ∧
          sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧ sourceMarkedFunction P g p x ≠ 0 ∧
          ‖sourceModelRelativeError P g p L S Bc Yc κ x‖ ≤ C*Real.exp (-a0*h)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 4*d →
          ‖(sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (C*h*d)) ∧
        (∀ x ∈ Icc (0 : ℝ) d,
          ‖(sourceMarkedFunction P g p x-sourceFiniteModel g p L S Bc Yc κ x)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (-a0*h+C*h*d)) ∧
        (∀ z : ℂ, ‖z‖ ≤ d/4 →
          ‖(sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (-a*h)) ∧
        (∀ k : ℕ, (k : ℝ) < η*h →
          ‖WP.coeff (sourceMarkedFunction P g p) k-
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
              C*extractionQ g p k*Real.exp (-a*h)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ioo (0 : ℝ) xCritical, (k : ℝ) = h*Psi x →
          let σ := Real.sqrt (h*euler Psi x)
          let m := min h (k : ℝ)
          let F := sourceCentered (sourceMarkedFunction P g p) x σ k
          let M := sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k
          AnalyticOnNhd ℂ F (Metric.ball 0 (c*Real.sqrt m)) ∧
          AnalyticOnNhd ℂ M (Metric.ball 0 (c*Real.sqrt m)) ∧
          (∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt m →
            (x : ℂ)*Complex.exp (w/(σ : ℂ)) ∈ U ∧
            x*Real.exp (w.re/σ) ∈ Ioo (0 : ℝ) xCritical ∧
            ‖F w‖ ≤ C*Real.exp (C*‖w‖^2+C*‖w‖) ∧
            ‖M w‖ ≤ C*Real.exp (C*‖w‖^2+C*‖w‖)) ∧
          (∀ u : ℝ, |u| ≤ c*Real.sqrt m →
            F u = M u*(1+sourceModelRelativeError P g p L S Bc Yc κ (x*Real.exp (u/σ)))/
              (1+sourceModelRelativeError P g p L S Bc Yc κ x) ∧
            ‖F u-M u‖ ≤ C*Real.exp (-a0*h+C*u^2+C*|u|)) ∧
          ((η*h ≤ (k : ℝ)) →
            let T := τ*Real.sqrt h
            4*T ≤ c*Real.sqrt m ∧ T < Real.pi*σ ∧
            (∀ t ∈ Icc (-T) T,
              ‖F ((t : ℂ)*Complex.I)-M ((t : ℂ)*Complex.I)‖ ≤ C*Real.exp (-a*h)) ∧
            ‖∫ t : ℝ in -T..T, F ((t : ℂ)*Complex.I)-M ((t : ℂ)*Complex.I)‖ ≤
              C*Real.exp (-a*h) ∧
            (∫ t : ℝ in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
              ‖F ((t : ℂ)*Complex.I)‖) ≤ C*Real.exp (-a*h) ∧
            (∫ t : ℝ in -T..T, ‖M ((t : ℂ)*Complex.I)‖) ≤ C ∧
            ‖WP.coeff (sourceMarkedFunction P g p) k-
              (x : ℂ)⁻¹^k/(2*(Real.pi : ℂ)*(σ : ℂ))*
                ∫ t : ℝ in -T..T,
                  Complex.exp (-Complex.I*(k : ℂ)*(t : ℂ)/(σ : ℂ))*
                    sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(t : ℂ)/(σ : ℂ)))‖ ≤
                      C*extractionQ g p k*Real.exp (-a*h)) ∧
          (Psi x ≤ νstar →
            (∀ t ∈ Icc (-(Real.pi*σ)) (Real.pi*σ),
              ‖M ((t : ℂ)*Complex.I)‖ ≤ C*Real.exp (-cPhase*t^2)) ∧
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
              (x : ℂ)⁻¹^k/(2*(Real.pi : ℂ))*
                ∫ θ : ℝ in -Real.pi..Real.pi,
                  Complex.exp (-Complex.I*(k : ℂ)*(θ : ℂ))*
                    sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(θ : ℂ))))) ∧
        (∀ k : ℕ, (k : ℝ)/h ≤ νstar →
          ‖WP.coeff (sourceMarkedFunction P g p) k-
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
              C*extractionQ g p k*Real.exp (-a*h))) := by
  obtain ⟨Ω,U,L,S,Bc,Yc,Cfe,Bfe,cFE,κ,a0,Cr,Hr,cU,hfamily,hsource,hcFE,hκ,hκFE,hκB,
    ha0,hCr,hHr,hcU,hmap,hnative⟩ := actual_joint_source_real_and_domain P p hp
  have hCrp : 0 < Cr := zero_lt_one.trans_le hCr
  have hHrp : 0 < Hr := zero_lt_one.trans hHr
  obtain ⟨νcoeff,Coi,bo,Hoi,hνcoeff,hCoi,hbo,_hHoi,horiginCoeff⟩ :=
    source_origin_coefficient_comparison P p hp Ω U L S Bc Yc Cfe Bfe κ a0 Hr
      hfamily hsource hκ ha0 hHrp (fun g hg => by
        have hn := hnative g hg
        exact ⟨hn.1.le,hn.2.2.2.2.2.1,hn.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2⟩)
  obtain ⟨xν,Qν,Z,R,rsrc,Camp,νp,Cpo,Bpo,hOrd,hBall,hYeq,hZmap,hCamp,hνp,hνpR,hCpo,hBpo,
    hAmpA,hAmpB,hmatch,hLead0,hLead,hcoefA,hcoefB,hcoef0,hPoissonError,_hterms⟩ :=
    given_source_poisson_bounds P p Ω U L S Bc Yc Cfe Bfe hfamily hsource
  have hrsrc := hOrd.2.1
  obtain ⟨ρ,Cs,hρ,hρsrc,hρx,hCs,hUρ,hlocal,hvarOrigin,hcircle⟩ :=
    given_source_origin_geometry p Ω U S Bc Yc rsrc hrsrc hsource hBall
  let Do : ℝ := Cs+4
  have hDo : 0 < Do := by dsimp only [Do];linarith only [hCs]
  obtain ⟨ν0,νstar,d,η,hν0,hν0p,hνstar,hνstar0,hνstarc,hd,hdρ,hda,h4dρ,hη,hηstar,hsmallPosition,hsmallMean⟩ :=
    source_common_thresholds νp νcoeff ρ Do a0 hνp hνcoeff hρ hρx hDo ha0
  obtain ⟨c,D,τs,b,Cslt,Hs,hc,_hccU,hD,hτs,hb,hCslt,_hHs,hTilt⟩ :=
    given_source_joint_tilt_comparison P p hp Ω U L S Bc Yc κ a0 Cr Hr cU η ha0 hCrp hcU hη hsource hmap (fun g hg => by
      have hn := hnative g hg
      exact ⟨fun z hz => ⟨(hn.2.2.2.2.2.1 z hz).2.1,(hn.2.2.2.2.2.1 z hz).2.2.1⟩,
        hn.2.2.2.1,fun x hx => ⟨(hn.2.2.2.2.1 x hx).2.2.1,(hn.2.2.2.2.1 x hx).2.2.2.1,
          (hn.2.2.2.2.1 x hx).2.2.2.2⟩⟩)
  have hτcap : 0 < min τs (1:ℝ) := lt_min hτs zero_lt_one
  obtain ⟨τ,aTail,Ctail,Ht,hτ,hτcap',hat,hCtail,_hHt,hActualTail⟩ :=
    actual_source_linear_fourier_tail P p hp η (min τs 1) hη hτcap
  have hτs' : τ ≤ τs := hτcap'.trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := hτcap'.trans (min_le_right _ _)
  obtain ⟨ct,Cf,hct,hCf,hFourier⟩ := actual_marked_fourier_integral_tails P
  obtain ⟨Dp,Hp,hDp,_hHp,hPrefactor⟩ := actual_source_prefactor_constants η hη
  let Cl : ℝ := 4*τ*Cslt/b
  let Co : ℝ := (Cr+2)*Do
  let Cc : ℝ := Dp*(Cr*Cf+Cf+Cl)/(2*Real.pi)
  have hCl : 0 < Cl := by dsimp only [Cl];positivity
  have hCo : 0 < Co := by dsimp only [Co];positivity
  have hCc : 0 < Cc := by dsimp only [Cc];positivity
  let C : ℝ := 1+16+Cr+D+Cslt+Ctail+Cf+Coi+Co+4*Do+Cl+Cc
  have hC := source_common_upper_constant Cr D Cslt Ctail Cf Coi Co Do Cl Cc
    hCrp hD hCslt hCtail hCf hCoi hCo hDo hCl hCc
  let a : ℝ := min (a0/4) (min bo (min (b/2) (min aTail (ct*τ^2))))
  have ha : 0 < a := lt_min (by positivity) (lt_min hbo (lt_min (by positivity) (lt_min hat (by positivity))))
  have haquarter : a ≤ a0/4 := min_le_left _ _
  have hao : a ≤ bo := (min_le_right _ _).trans (min_le_left _ _)
  have habhalf : a ≤ b/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hat' : a ≤ aTail := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hact : a ≤ ct*τ^2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have haa0 : a ≤ a0 := haquarter.trans (by linarith only [ha0])
  have hab : a ≤ b := habhalf.trans (by linarith only [hb])
  have hac : a ≤ min a0 (min (ct*τ^2) (b/2)) := le_min haa0 (le_min hact habhalf)
  let cPhase : ℝ := min (1/2) (1/(4*Real.pi^2))
  have hcPhase : 0 < cPhase := lt_min (by norm_num) (by positivity)
  have hcPhaseHalf : cPhase ≤ 1/2 := min_le_left _ _
  have hcPhaseGauss : cPhase ≤ 1/(4*Real.pi^2) := min_le_right _ _
  let H : ℝ := max Hr (max Hoi (max Hs (max Ht (max Hp 32))))
  have hH : 1 < H := hHr.trans_le (le_max_left _ _)
  have hHbound : Hr ≤ H ∧ Hoi ≤ H ∧ Hs ≤ H ∧ Ht ≤ H ∧ Hp ≤ H ∧ 32 ≤ H := by
    have h1 : max Hoi (max Hs (max Ht (max Hp 32))) ≤ H := le_max_right _ _
    have h2 : max Hs (max Ht (max Hp 32)) ≤ H := (le_max_right _ _).trans h1
    have h3 : max Ht (max Hp 32) ≤ H := (le_max_right _ _).trans h2
    have h4 : max Hp 32 ≤ H := (le_max_right _ _).trans h3
    exact ⟨le_max_left _ _,(le_max_left _ _).trans h1,(le_max_left _ _).trans h2,
      (le_max_left _ _).trans h3,(le_max_left _ _).trans h4,(le_max_right _ _).trans h4⟩
  have hLa := hfamily.2.2.2.2.1
  have hcover := hfamily.2.1
  have hCoeffRoom : ∀ x ∈ Ioo (0:ℝ) xCritical, Psi x ≤ ν0 → (x:ℂ) ∈ Metric.ball 0 rsrc := by
    intro x hx hν
    have hxsmall := hsmallMean x hx hν
    have hlt : x < rsrc := by linarith only [hxsmall,hρsrc,hρ]
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le] using hlt
  refine ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,Camp,Cpo,Bpo,C,H,
    hfamily,hsource,hcFE,hκ,hκFE,hκB,hrsrc,hOrd,hBall,hYeq,hZmap,hν0,hν0p.trans hνpR,hνstar,hνstar0,hd,
    h4dρ.trans hρsrc.le,(Metric.closedBall_subset_closedBall h4dρ).trans hUρ,hCamp,hCpo,hBpo,hAmpA,hAmpB,
    ?_,hLead0,?_,?_,?_,hcoef0,hη,hηstar,hτ,ha0,ha,haa0,hc,hcPhase,hC.1,hH,hsmallPosition,hCoeffRoom,?_,?_⟩
  · intro ν hν
    exact hmatch ν ⟨hν.1,hν.2.trans hν0p.le⟩
  · intro ν hν
    exact hLead ν (hν.trans hν0p.le)
  · intro j
    exact (hcoefA j).mono (Metric.ball_subset_ball hν0p.le)
  · intro j ν hν
    exact hcoefB j ν (hν.trans hν0p)
  · intro x hx hν θ
    have hxsmall := hsmallMean x hx (hν.trans hνstar0.le)
    have hcirc := hcircle x ⟨hx.1,by linarith⟩ θ
    refine ⟨hcirc.1,hcirc.2.trans ?_⟩
    have hcos : 0 ≤ 1-Real.cos θ := sub_nonneg.mpr (Real.cos_le_one _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcPhaseHalf) (mul_nonneg hx.1.le hcos)]
  · intro g hs hg
    dsimp only
    let h : ℝ := complexity g p
    let J := ⌊κ*h⌋₊
    have hgr : Hr ≤ h := hHbound.1.trans hg
    have hgo : Hoi ≤ h := hHbound.2.1.trans hg
    have hgs : Hs ≤ h := hHbound.2.2.1.trans hg
    have hgt : Ht ≤ h := hHbound.2.2.2.1.trans hg
    have hgp : Hp ≤ h := hHbound.2.2.2.2.1.trans hg
    have hh32 : 32 ≤ h := hHbound.2.2.2.2.2.trans hg
    have hh1 : 1 ≤ h := by linarith only [hh32]
    have hh : 0 < h := zero_lt_one.trans_le hh1
    have hn := hnative g hgr
    have hP := hn.2.2.2.2.2.1
    have hphys := hn.2.2.2.2.1
    have hPi := hn.2.2.2.2.2.2.1
    have hOD := given_source_origin_disk_comparison P g p hp hs Ω U L S Bc Yc κ ρ Cs Cr a0 d hρ hρx hCs hCrp ha0
      hh1 hd hdρ hda hsource hUρ hLa (fun z hz => ⟨(hlocal z hz).1,(hlocal z hz).2.2.2⟩)
      (fun z hz => (hP z hz).2.2.1)
      (fun x hx => ⟨(hphys x ⟨hx.1,hx.2.trans_lt hρx⟩).2.2.1,(hphys x ⟨hx.1,hx.2.trans_lt hρx⟩).2.2.2.2⟩)
    refine ⟨hn.1,hn.2.1,?_,?_,?_,hn.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      exact (hn.2.2.1 z hz).trans (div_le_div_of_nonneg_right hC.2.2.1 hh.le)
    · intro k hk
      simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using
        given_source_poisson_coefficient P p Ω U L S Bc Yc xν Qν Z Cfe Bfe R rsrc hfamily hsource hOrd g k κ hh
          (hk.trans_lt (hν0p.trans hνpR))
    · intro k K hk hKJ hK
      simpa only [h,J,Complex.ofReal_div,Complex.ofReal_natCast] using
        hPoissonError h k K J hh (hk.trans hν0p.le) hK hKJ.le hn.1.le
    · intro x hx
      have he := hphys x hx
      exact ⟨by simpa only [Complex.ofReal_mul,Complex.ofReal_div] using he.1,
        he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.trans
          (mul_le_mul_of_nonneg_right hC.2.2.1 (Real.exp_pos _).le)⟩
    · intro z hz
      have hzor : ‖z‖ ≤ ρ := hz.trans h4dρ
      have he := hOD.1 z hzor
      apply he.trans
      apply source_mul_exp_enlarge Co C (Do*h*‖z‖) (C*h*d) hCo.le hC.2.2.2.2.2.2.2.1
      have hz' := mul_le_mul_of_nonneg_left hz (mul_nonneg hDo.le hh.le)
      have hc' := mul_le_mul_of_nonneg_right hC.2.2.2.2.2.2.2.2.1 (mul_nonneg hh.le hd.le)
      nlinarith only [hz',hc']
    · intro x hx
      have hxρ : x ∈ Icc (0:ℝ) ρ := ⟨hx.1,by linarith only [hdρ,hx.2,hρ]⟩
      apply (hOD.2.1 x hxρ).trans
      apply source_mul_exp_enlarge (Cr*Do) C (-a0*h+Do*h*x) (-a0*h+C*h*d) (by positivity)
      · have hcCo := hC.2.2.2.2.2.2.2.1
        dsimp only [Co] at hcCo
        nlinarith only [hcCo,hDo]
      · have hcDo : Do ≤ C := by linarith only [hC.2.2.2.2.2.2.2.2.1,hDo]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hDo.le hh.le)).trans
          (by nlinarith only [mul_le_mul_of_nonneg_right hcDo (mul_nonneg hh.le hd.le)]))
    · intro z hz
      exact (hOD.2.2 z hz).trans (by
        simpa only [mul_one] using (source_exp_weight_enlarge Co C (a0/4) a h 1 hCo.le hC.2.2.2.2.2.2.2.1
          (by norm_num) haquarter hh.le))
    · intro k hk
      have hkh : (k:ℝ)/h ≤ νcoeff := by
        have ht : (k:ℝ)/h < η := (div_lt_iff₀ hh).mpr hk
        linarith only [hηstar,hνstarc,ht,hνstar]
      have hQ := WP.Analysis.V5.actual_extractionQ_positive g p k hh
      exact (horiginCoeff g k hgo hkh).trans
        (source_exp_weight_enlarge Coi C bo a h (extractionQ g p k) hCoi.le hC.2.2.2.2.2.2.1 hQ.le hao hh.le)
    · intro k hk x hx hroot
      let σ : ℝ := Real.sqrt (h*euler Psi x)
      let m : ℝ := min h (k:ℝ)
      let F := sourceCentered (sourceMarkedFunction P g p) x σ k
      let M := sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k
      have ht := hTilt g hs hgs k hk x hx hroot
      refine ⟨ht.1.mono Metric.ball_subset_closedBall,ht.2.1.mono Metric.ball_subset_closedBall,?_,?_,?_,?_⟩
      · intro w hw
        have he := ht.2.2.1 w hw
        exact ⟨he.1,he.2.1,(he.2.2.1).trans
          (source_quadratic_growth_enlarge Cslt D C ‖w‖ (by linarith only [hCslt]) hC.2.2.2.2.1 hC.2.2.2.1 (norm_nonneg _)),
          (he.2.2.2).trans (source_quadratic_growth_enlarge 4 D C ‖w‖ (by norm_num)
            (by linarith only [hC.2.1]) hC.2.2.2.1 (norm_nonneg _))⟩
      · intro u hu
        refine ⟨(ht.2.2.2.1 u hu).1,(ht.2.2.2.1 u hu).2.trans ?_⟩
        apply source_mul_exp_enlarge Cslt C _ _ (by linarith only [hCslt]) hC.2.2.2.2.1
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC.2.2.2.1 (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right hC.2.2.2.1 (abs_nonneg _))
      · intro hlarge
        let T : ℝ := τ*Real.sqrt h
        have hT : 0 ≤ T := by dsimp only [T];positivity
        have hTle : T ≤ τs*Real.sqrt h := mul_le_mul_of_nonneg_right hτs' (Real.sqrt_nonneg h)
        have hswin := ht.2.2.2.2 hlarge
        have htail := hActualTail g hs hgt k hlarge x hx hroot
        have hpoint (t : ℝ) (htT : t ∈ Icc (-T) T) :
            ‖F ((t:ℂ)*Complex.I)-M ((t:ℂ)*Complex.I)‖ ≤ Cslt*Real.exp (-b*h) := by
          apply hswin.2
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
          exact (abs_le.mpr ⟨by linarith [htT.1],htT.2⟩).trans hTle
        have hMr : T ≤ c*Real.sqrt m := hTle.trans (by linarith only [hswin.1,hTle,hT])
        have hMint := source_centered_model_axis_integrable M (c*Real.sqrt m) T hT hMr ht.2.1
        have hh32N : 32 ≤ complexity g p := by
          exact_mod_cast (show (32:ℝ) ≤ (complexity g p:ℝ) from hh32)
        obtain ⟨hfull,houter⟩ := hFourier g p hp hs hh32N x hx
        have hInts := source_central_integrals_from_actual_l1 P g p k x σ τ b Cslt Cf hτ hb (by linarith only [hCslt]) hh1 hx rfl hroot M
          htail.2.1.le hMint hfull hpoint
        have hTsq : T^2=τ^2*h := by dsimp only [T];rw [mul_pow,Real.sq_sqrt hh.le]
        have hTsqlt : T^2 ≤ h := by
          rw [hTsq]
          have htau : τ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hτ.le hτ1 2
          simpa only [one_mul] using mul_le_mul_of_nonneg_right htau hh.le
        have houter' : (∫ t : ℝ in (Icc (-T) T)ᶜ,‖scaledMarkedFourier P g p x t‖) ≤ Cf*Real.exp (-(ct*τ^2)*h) := by
          simpa only [hTsq,neg_mul,mul_assoc] using houter T hT hTsqlt
        have hY := inverseY_branch x ⟨hx.1.le,hx.2⟩
        have hYc : inverseY x ∈ Icc (0:ℝ) y₀ := ⟨hY.1.1,hY.1.2.le⟩
        let z : ℂ := finiteMarkedFactor L h J (inverseY x:ℂ)
        have hz := hP (inverseY x:ℂ) (hcover _ hYc)
        have hMvalue : sourceFiniteModel g p L S Bc Yc κ x = (markedModel g p (inverseY x)/Real.pi:ℂ)*z := by
          rw [(hphys x ⟨hx.1.le,hx.2⟩).1]
          dsimp only [z]
          rw [hPi (inverseY x) hYc]
          push_cast
          rfl
        have hPre := hPrefactor g p k hs hgp hlarge x hx hroot
        have hB := hPre.2 _ z hMvalue hz.2.2.1
        have hCoef := actual_source_central_coefficient_transfer P g p k hp hs hk x τ b (ct*τ^2) a0 Cslt Cf Cr Dp hh1 hx hroot
          hτ hb (by positivity) ha0 (by linarith only [hCslt]) hCf.le hCrp.le hDp.le (sourceFiniteModel g p L S Bc Yc κ)
          (hphys x ⟨hx.1.le,hx.2⟩).2.2.1 htail.2.1.le hMint hpoint houter' hfull hB
          (hphys x ⟨hx.1.le,hx.2⟩).2.2.2.2
        refine ⟨by linarith only [hswin.1,hTle,hT],htail.2.1,?_,?_,?_,?_,?_⟩
        · intro t htT
          exact (hpoint t htT).trans (by simpa only [mul_one] using (source_exp_weight_enlarge Cslt C b a h 1
            (by linarith only [hCslt]) hC.2.2.2.2.1 (by norm_num) hab hh.le))
        · exact hInts.2.trans (by simpa only [Cl,mul_one] using (source_exp_weight_enlarge Cl C (b/2) a h 1
            hCl.le hC.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) habhalf hh.le))
        · exact htail.2.2.trans (by simpa only [mul_one] using (source_exp_weight_enlarge Ctail C aTail a h 1
            hCtail.le hC.2.2.2.2.2.1 (by norm_num) hat' hh.le))
        · exact hInts.1.trans hC.2.2.2.2.2.2.2.2.2.1
        · exact hCoef.trans (by simpa only [Cc,Cl] using (source_exp_weight_enlarge Cc C (min a0 (min (ct*τ^2) (b/2))) a h
            (extractionQ g p k) hCc.le hC.2.2.2.2.2.2.2.2.2.2.2 hPre.1.le hac hh.le))
      · intro hlow
        have hxl := hsmallMean x hx (hlow.trans hνstar0.le)
        have hCirc := given_source_origin_circle_gaussian P g p k hs Ω U L S Bc Yc κ ρ hsource hUρ hLa
          (fun z hz => ⟨(hlocal z hz).2.2.1,(hlocal z hz).2.2.2⟩) (fun z hz => ⟨(hP z hz).2.1,(hP z hz).2.2.1⟩)
          (fun y hy θ => (hcircle y hy θ).2) hh x ⟨hx.1,by linarith only [hxl,hρ]⟩ hx.2
          (hvarOrigin x ⟨hx.1.le,by linarith only [hxl,hρ]⟩)
        refine ⟨?_,hCirc.2⟩
        intro t htT
        apply (hCirc.1 t htT).trans
        apply source_mul_exp_enlarge 16 C _ _ (by norm_num) hC.2.1
        have ht := mul_le_mul_of_nonneg_right hcPhaseGauss (sq_nonneg t)
        calc
          -t^2/(4*Real.pi^2) = -((1/(4*Real.pi^2))*t^2) := by ring
          _ ≤ -(cPhase*t^2) := neg_le_neg ht
          _ = -cPhase*t^2 := by ring
    · intro k hk
      have hQ := WP.Analysis.V5.actual_extractionQ_positive g p k hh
      exact (horiginCoeff g k hgo (hk.trans hνstarc)).trans
        (source_exp_weight_enlarge Coi C bo a h (extractionQ g p k) hCoi.le hC.2.2.2.2.2.2.1 hQ.le hao hh.le)

end WP.HigherOrder.V5
