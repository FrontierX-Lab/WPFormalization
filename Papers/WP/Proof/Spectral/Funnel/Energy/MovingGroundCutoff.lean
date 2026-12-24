import Papers.WP.Proof.Spectral.Funnel.Energy.NativeFunnelCut
import Papers.WP.Proof.Spectral.V5NumericalDefinitions

/-! The actual closed model cutoff at the common moving-edge radius (K.17).
The scalar radius and width are exactly the already used WP edge definitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification ConvexDomain
open scoped UpperHalfPlane MatrixGroups InnerProductSpace _root_.Topology

/-- The actual cutoff graph pair and its uniform rescaled residual at (K.17). -/
def MovingGroundCutoffAtEdgeRadius (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (g : ℕ) (c a : ℝ) : Prop :=
  let C := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
  let R := edgeRadius g c
  let l := edgeTransition c
  ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
    (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
    (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
      let W := hw.toLp w
      (W,d) ∈ ActualOperator.closedDifferentialGraph Γ ∧ 0 < ‖W‖^2 ∧
      ‖d - β • W‖ / c^2 ≤ C * Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g)))

/-- The cutoff scaled by the paper's (c^2), on the exact same model geometry and
operator. The exponent is slightly sharper because the transition occupies
the outer half of the permitted strip. -/
theorem actual_normalized_ground_cut_at_K17 (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (β k : ℝ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hCut : NormalizedGroundFunnelCut Γ u β k γ hγ)
    (g : ℕ) (c a : ℝ) (hc : 0 < c) (hk : Real.sqrt a * c ≤ k) :
    MovingGroundCutoffAtEdgeRadius Γ u β γ hγ g c a := by
  let C := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
  let l := edgeTransition c
  let R := edgeRadius g c
  have hl : 0 < l := inv_pos.mpr hc
  have hR : l ≤ R := by
    rw [show l = 1/c by simp [l, edgeTransition, one_div]]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (c * Real.log g)]) hc.le
  obtain ⟨χ,hχ,hB,hNear,hFar,hD₁,hD₂,hw,d,hGraph,hRes,hMass,_⟩ := hCut R l hl hR
  refine ⟨χ,hχ,hB,hNear,hFar,hD₁,hD₂,hw,d,hGraph,hMass,?_⟩
  have hcR : c * R = 2 + Real.sqrt (c * Real.log g) := by
    dsimp only [R,edgeRadius]
    field_simp [hc.ne']
  have hExp : Real.exp (-k*R) ≤ Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g))) := by
    apply Real.exp_le_exp.mpr
    rw [← hcR]
    have h := mul_le_mul_of_nonneg_right hk (hl.le.trans hR)
    linarith only [show Real.sqrt a * (c*R) ≤ k*R by rw [← mul_assoc]; exact h]
  have hC : 0 ≤ C := by dsimp only [C]; positivity [uniformFunnelCutoffConstant_pos]
  have hPow : l⁻¹^2 = c^2 := by simp [l,edgeTransition]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  rw [hPow] at hRes
  calc
    _ ≤ C * c^2 * Real.exp (-k*R) := hRes
    _ ≤ C * c^2 * Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g))) :=
      mul_le_mul_of_nonneg_left hExp (mul_nonneg hC (sq_nonneg _))
    _ = _ := by ring

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

private theorem moving_sqrt_deficit (a c d : ℝ) (ha : 0 < a) (hDef : a*c^2 ≤ d) :
    Real.sqrt a * c ≤ Real.sqrt d := by
  by_contra! h
  have hd : 0 ≤ d := (mul_nonneg ha.le (sq_nonneg c)).trans hDef
  have hh := pow_lt_pow_left₀ h (Real.sqrt_nonneg d) (by decide : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hd] at hh
  exact (not_lt_of_ge hDef) hh

/-- Uniform cutoff residual for the native moving-edge pants of deficit at
least (a c^2), at the original radius and width of (K.17). -/
theorem actual_model_ground_cut_at_K17 (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist)
    (g : ℕ) (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hDef : a*c^2 ≤ 1/4 - actualFunnelEnergy F s) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧ translationLength (γ : SL(2, ℝ)) = s.val ∧
      MovingGroundCutoffAtEdgeRadius Γ u β γ hγ g c a := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  have hk : Real.sqrt a * c ≤ k := moving_sqrt_deficit a c (1/4-β) ha hDef
  obtain ⟨u,hu,γ,hγ,hnorm,hLen,hCut⟩ := actual_model_ground_funnel_cut_K15_K16 D M N F hs s
  exact ⟨u,hu,γ,hγ,hnorm,hLen,actual_normalized_ground_cut_at_K17 Γ u β k γ hγ hCut g c a hc hk⟩

/-- The same native moving cutoff also has the actual physical support
area bound, with both complete cusp tails retained. -/
theorem actual_model_ground_cut_at_K17_with_support_area (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist)
    (g : ℕ) (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hDef : a*c^2 ≤ 1/4 - actualFunnelEnergy F s) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧ translationLength (γ : SL(2, ℝ)) = s.val ∧
      GroundFunnelCutoffSupportBound Γ u s.val γ hγ ∧
      MovingGroundCutoffAtEdgeRadius Γ u β γ hγ g c a := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  have hk : Real.sqrt a * c ≤ k := moving_sqrt_deficit a c (1/4-β) ha hDef
  obtain ⟨u,hu,γ,hγ,hnorm,hLen,hArea,hCut⟩ :=
    actual_model_ground_funnel_cut_K15_K16_with_area D M N F hs s
  exact ⟨u,hu,γ,hγ,hnorm,hLen,hArea,actual_normalized_ground_cut_at_K17 Γ u β k γ hγ hCut g c a hc hk⟩

/-- The exact envelope of the rescaled native residual tends to zero under
the original moving-window assumption, uniformly in all admissible waists. -/
theorem moving_ground_cutoff_error_tendsto_zero (n : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
    (hlog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    Tendsto (fun g =>
      (4 * Real.sqrt 40 * uniformFunnelCutoffConstant) *
        Real.exp (-Real.sqrt a * (2 + Real.sqrt (cuspScale g (n g) * Real.log g))))
      atTop (𝓝 0) := by
  let m (g : ℕ) := 2 + Real.sqrt (cuspScale g (n g) * Real.log g)
  have hS := Real.tendsto_sqrt_atTop.comp hlog
  have hM : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [hS.eventually (eventually_ge_atTop t)] with g hg
    change t ≤ 2 + Real.sqrt (cuspScale g (n g) * Real.log g)
    change t ≤ Real.sqrt (cuspScale g (n g) * Real.log g) at hg
    linarith only [hg]
  have hNeg := hM.atTop_mul_const_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr ha))
  have hE : Tendsto (fun g => Real.exp (-Real.sqrt a * m g)) atTop (𝓝 0) := by
    have he : (Real.exp ∘ fun g => m g * (-Real.sqrt a)) =
        fun g => Real.exp (-Real.sqrt a * m g) := by
      funext g
      rw [Function.comp_apply, mul_comm]
    rw [← he]
    exact Real.tendsto_exp_atBot.comp hNeg
  simpa only [mul_zero] using (hE.const_mul (4 * Real.sqrt 40 * uniformFunnelCutoffConstant))

end WP.V5.Spectral.FunnelModes
