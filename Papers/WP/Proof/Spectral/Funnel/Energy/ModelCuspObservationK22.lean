import Papers.WP.Proof.Spectral.Funnel.Energy.ModelCuspObservationK20
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistProfileBasics

/-! The original normalized observation lower bound on a fixed deficit
window, as in (K.22). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w
namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane ENNReal

private theorem fixed_deficit_window_normalization (a b C : ℝ)
    (ha : 0 < a) (hab : a < b) (hC : 0 < C) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
      ∀ c s k : ℝ, 0 < c → c < c₀ → 0 < s → 0 < k →
        a ≤ k^2/c^2 → k^2/c^2 ≤ b →
        let w := 2*Real.cosh (s/4)
        k^2=heckeDeficit w →
          3 ≤ w ∧ K*c^(C+1) ≤ Real.sqrt (k/(1+s))*w^(-C) := by
  obtain ⟨E,W,hE,hW,hTail⟩ := actual_deficit_tail_estimate
  let R := max (3:ℝ) W
  have hR : 3 ≤ R := le_max_left ..
  have hb : 0 < b := ha.trans hab
  have hδ : 0 < heckeDeficit R := (heckeDeficit_bounds_closed R (by linarith)).1
  let c₀ := Real.sqrt (heckeDeficit R/(2*b))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hδ (by positivity))
  have hc₀sq : c₀^2=heckeDeficit R/(2*b) := Real.sq_sqrt (by positivity)
  let B := Real.sqrt ((E+1)/a)
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hBsq : B^2=(E+1)/a := Real.sq_sqrt (by positivity)
  let d := Real.sqrt a/(5*B)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨c₀,Real.sqrt d*B^(-C),hc₀,by positivity,?_⟩
  intro c s k hc hsmall hs hk hLower hUpper
  dsimp only
  intro hExact
  let w := 2*Real.cosh (s/4)
  have hw₂ : 2 ≤ w := waist_coordinate_ge_two s
  have hw₀ : 0 < w := by linarith
  have hCsq : 0 < c^2 := sq_pos_of_pos hc
  have hcδ : b*c^2 < heckeDeficit R := by
    have hh := pow_lt_pow_left₀ hsmall hc.le (by decide : (2:ℕ)≠0)
    rw [hc₀sq] at hh
    have hq := (lt_div_iff₀ (by positivity : 0 < 2*b)).mp hh
    nlinarith [mul_nonneg hb.le hCsq.le]
  have hA : a*c^2≤k^2 := (le_div_iff₀ hCsq).mp hLower
  have hU : k^2≤b*c^2 := (div_le_iff₀ hCsq).mp hUpper
  have hRw : R < w := by
    by_contra! hwR
    have hRδ := heckeDeficit_strictAntiOn.antitoneOn (show w∈Ici (2:ℝ) from hw₂)
      (show R∈Ici (2:ℝ) from by change 2 ≤ R; linarith) hwR
    rw [←hExact] at hRδ
    exact (not_lt_of_ge hRδ) (hU.trans_lt hcδ)
  have h₃ : 3 ≤ w := hR.trans hRw.le
  have hT : k^2≤(E+1)/w^2 := hExact ▸ (hTail w ((le_max_right (3:ℝ) W).trans hRw.le)).2
  have hBw : w≤B/c := by
    apply (le_div_iff₀ hc).mpr
    apply (sq_le_sq₀ (by positivity) hB.le).mp
    rw [hBsq]
    apply (le_div_iff₀ ha).mpr
    have hh := (le_div_iff₀ (sq_pos_of_pos hw₀)).mp (hA.trans hT)
    nlinarith
  have hkc : Real.sqrt a*c≤k := by
    apply (sq_le_sq₀ (by positivity) hk.le).mp
    rw [mul_pow,Real.sq_sqrt ha.le]
    exact hA
  have hEw : Real.exp (s/4)≤w := by
    change Real.exp (s/4)≤2*Real.cosh (s/4)
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(s/4))]
  have hS : 1+s≤5*(B/c) := by
    have hSw : s/4≤w := ((Real.add_one_le_exp (s/4)).trans hEw).trans' (by linarith)
    linarith
  have hMS : Real.sqrt d*c≤Real.sqrt (k/(1+s)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt (by positivity)]
    apply (le_div_iff₀ (by positivity : 0 < 1+s)).mpr
    calc
      _ ≤ (d*c^2)*(5*(B/c)) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = Real.sqrt a*c := by unfold d; field_simp [hB.ne',hc.ne']
      _ ≤ k := hkc
  have hInv : (B/c)^(-C)≤w^(-C) :=
    (Real.rpow_le_rpow_iff_of_neg (div_pos hB hc) hw₀ (neg_lt_zero.mpr hC)).mpr hBw
  refine ⟨h₃,?_⟩
  calc
    _ = (Real.sqrt d*c)*(B/c)^(-C) := by
      rw [Real.rpow_add hc,Real.rpow_one,Real.div_rpow hB.le hc.le,Real.rpow_neg hc.le]
      have hCP : c^C≠0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      field_simp
    _ ≤ _ := mul_le_mul hMS hInv (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- On each fixed positive rescaled deficit window, the same actual first-cusp
ground observation is bounded below by a fixed power of c. The exponent is
universal and the coefficient and cutoff are independent of s and c. -/
theorem actual_model_cusp_observation_deficit_window_K22
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) :
    ∃ j : ℝ, 0 < j ∧ ∀ a b : ℝ, 0 < a → a < b →
      ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
      ∀ (c : ℝ) (s : Waist), 0 < c → c < c₀ →
        let Γ := actualFunnelGroup s
        let := F.discrete s
        let := F.free s
        let β := actualFunnelEnergy F s
        let k := Real.sqrt (1/4-β)
        let w := 2*Real.cosh (s.val/4)
        a ≤ k^2/c^2 → k^2/c^2 ≤ b →
          let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
          ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u),
            ‖hu.1.2.toLp u‖=1 ∧
            hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
            (∀ p, (u p).im=0 ∧ 0 < (u p).re) ∧
            K*c^j ≤ (∫ p in A, (u p).re ∂ActualPDE.surfaceArea Γ)/(ActualPDE.surfaceArea Γ A).toReal := by
  obtain ⟨C₀,C,hC₀,hC,hObs⟩ := actual_model_cusp_observation_K20 D M N F hs hCY
  refine ⟨C+1,by linarith,?_⟩
  intro a b ha hab
  obtain ⟨c₀,K,hc₀,hK,hWindow⟩ := fixed_deficit_window_normalization a b C ha hab hC
  refine ⟨c₀,C₀*K,hc₀,mul_pos hC₀ hK,?_⟩
  intro c s hc hsmall
  dsimp only
  intro hLower hUpper
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  have hβ : β < 1/4 := (actual_funnel_energy_bounds F s).2
  have hk : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
  have hExact : k^2=heckeDeficit (2*Real.cosh (s.val/4)) := by
    rw [show k^2=1/4-β by exact Real.sq_sqrt (sub_nonneg.mpr hβ.le),actual_funnel_deficit]
  obtain ⟨hw,hComp⟩ := hWindow c s.val k hc hsmall s.property hk hLower hUpper hExact
  obtain ⟨u,hu,hNorm,hEig,hPos,hLowerObs⟩ := hObs s hw
  refine ⟨u,hu,hNorm,hEig,hPos,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hComp hC₀.le).trans (by simpa only [mul_assoc] using hLowerObs)

end WP.V5.Spectral.FunnelModes
