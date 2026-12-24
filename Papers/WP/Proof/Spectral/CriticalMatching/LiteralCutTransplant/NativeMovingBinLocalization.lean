import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeFunnelGraphTrial
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingBinEigenmode

/-! Actual K.17 cutoff states and rank-one eigenfunction matching in the
occupied bins of K.3. The trial has its original physical support and
ordinary closed Laplacian throughout. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.FunnelModes
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
  [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]

/-- For the literal K.17 state, its norm is bounded from below on a whole
fixed positive moving-deficit window. It can therefore be normalized
without losing the rescaled operator-error limit. A matched one-count
bin yields a genuine simple unit eigenfunction close to that exact trial,
whose support area is the original pants plus funnel-area bound. -/
theorem actual_native_K17_bin_eigenfunction
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (V : Set (OrbitSurface Δ)) (g : ℕ) (c a β w s t ρ : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hρ : 0 < ρ) (ht : t < 1/4)
    (hDef : a*c^2 ≤ 1/4-β)
    (hBand : β ∈ Icc (max s 0+ρ*c^2) (t-ρ*c^2))
    (hCount : ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ t} =
      ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ s} + 1)
    (hTrial : ActualNativeMovingFunnelTrial Δ V g c a β w) :
    let K := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
    let q := K * Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g)))
    let m := Real.sqrt (1-Real.exp (-4*Real.sqrt a))
    2*(q/(ρ*m)) < 1 →
    ∃ (S : Set (OrbitSurface Δ)) (p φ : ActualOperator.H Δ)
      (e : ActualOperator.LowEnergy),
      MeasurableSet S ∧ S ⊆ V ∧
      OrbitSurface.area Δ S ≤ ENNReal.ofReal (2*Real.pi) +
        ENNReal.ofReal (w * Real.sinh (edgeRadius g c+edgeTransition c)) ∧
      (∀ᵐ x ∂OrbitSurface.area Δ, x ∉ S → p x=0) ∧
      p ∈ (ActualOperator.laplacian Δ hG).domain ∧ ‖p‖ = 1 ∧
      e.val ∈ Ioc s t ∧ 0 < e.val ∧ |e.val-β| ≤ t-s ∧
      φ ∈ eigenspace (ActualOperator.laplacian Δ hG) e.val ∧ ‖φ‖ = 1 ∧
      Module.finrank ℂ (eigenspace (ActualOperator.laplacian Δ hG) e.val) = 1 ∧
      ‖p-φ‖ ≤ 4*(q/(ρ*m)) ∧
      OrbitSurface.area Δ V ≤ ENNReal.ofReal (2*Real.pi) + ENNReal.ofReal (w*Real.sinh (edgeGoodRadius g c)) ∧
      NormalizedTransplantedK17GroundState Δ V g c β w p := by
  dsimp only
  let Q := (4 * Real.sqrt 40 * uniformFunnelCutoffConstant) *
    Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g)))
  let m := Real.sqrt (1-Real.exp (-4*Real.sqrt a))
  let W := ActualOperator.H Δ
  let A := ActualOperator.laplacian Δ hG
  let k := Real.sqrt (1/4-β)
  let R := edgeRadius g c
  intro hSmall
  change 2*(Q/(ρ*m)) < 1 at hSmall
  obtain ⟨p,q,S,hGraph,hS,hSV,hSupp,_,hArea,hMass,_,hRes,hVArea,hGround⟩ := hTrial
  change 1-Real.exp (-2*k*R) ≤ ‖p‖^2 at hMass
  change ‖q-β • p‖/c^2 ≤ Q at hRes
  have hc₂ : 0<c^2 := sq_pos_of_pos hc
  have hB : 0<ρ*c^2 := mul_pos hρ hc₂
  have hM₀ : 0 < 1-Real.exp (-4*Real.sqrt a) := by
    apply sub_pos.mpr
    rw [←Real.exp_zero,Real.exp_lt_exp]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr ha)
  have hm : 0 < m := Real.sqrt_pos.mpr hM₀
  have hk : Real.sqrt a*c ≤ k := by
    have h := Real.sqrt_le_sqrt hDef
    rw [Real.sqrt_mul ha.le,Real.sqrt_sq_eq_abs,abs_of_pos hc] at h
    exact h
  have hR : 2/c ≤ R := by
    change 2/c ≤ (2+Real.sqrt (c*Real.log g))/c
    apply div_le_div_of_nonneg_right _ hc.le
    linarith only [Real.sqrt_nonneg (c*Real.log g)]
  have hKR : Real.sqrt a*2 ≤ k*R := by
    have heq : (Real.sqrt a*c)*(2/c) = Real.sqrt a*2 := by
      rw [mul_assoc,mul_div_cancel₀ _ hc.ne']
    exact heq ▸ mul_le_mul hk hR (div_nonneg (by norm_num) hc.le) (Real.sqrt_nonneg _)
  have hExp : Real.exp (-2*k*R) ≤ Real.exp (-4*Real.sqrt a) :=
    Real.exp_le_exp.mpr (by linarith only [hKR])
  have hpMass : m≤‖p‖ := by
    apply (sq_le_sq₀ hm.le (norm_nonneg _)).mp
    change (Real.sqrt (1-Real.exp (-4*Real.sqrt a)))^2≤_
    rw [Real.sq_sqrt hM₀.le]
    linarith only [hExp,hMass]
  have hp : 0<‖p‖ := hm.trans_le hpMass
  have hpq : (p,q) ∈ A.graph := by
    rw [ActualOperator.laplacian_graph]
    exact hGraph
  obtain ⟨u,hu,hAu⟩ := (LinearPMap.mem_graph_iff A).mp hpq
  let d : ℂ := ↑(‖p‖⁻¹ : ℝ)
  let v : A.domain := d • u
  have hd : ‖d‖=‖p‖⁻¹ := by
    rw [show d=((‖p‖⁻¹ : ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
  have hv : ‖(v : W)‖=1 := by
    change ‖d • (u : W)‖=1
    rw [norm_smul,hu,hd,inv_mul_cancel₀ hp.ne']
  have hResQ : ‖q-β • p‖ ≤ Q*c^2 := (div_le_iff₀ hc₂).mp hRes
  have hQ : 0≤Q := (div_nonneg (norm_nonneg _) hc₂.le).trans hRes
  let ζ := (Q/m)*c^2
  have hvRes : ‖A v-(β : ℂ) • (v : W)‖ ≤ ζ := by
    have he : A v-(β : ℂ) • (v : W) = d • (q-β • p) := by
      change A.toFun (d • u) - (β : ℂ) • (d • (u : W)) = _
      rw [map_smul,show A.toFun u=q from hAu,hu,smul_comm (β : ℂ) d,←smul_sub]
      rfl
    rw [he,norm_smul,hd]
    calc
      _ ≤ m⁻¹*(Q*c^2) := mul_le_mul (inv_le_inv₀ hp hm |>.2 hpMass) hResQ
        (norm_nonneg _) (inv_nonneg.mpr hm.le)
      _ = ζ := by dsimp only [ζ]; rw [div_eq_mul_inv]; ring
  have hRatio : ζ/(ρ*c^2) = Q/(ρ*m) := by
    dsimp only [ζ]
    field_simp [hm.ne',hc.ne',hρ.ne']
  obtain ⟨e,φ,he,hePos,hφ,hNorm,hRank,hClose⟩ :=
    actual_bin_simple_localization Δ hG hnc s t β (ρ*c^2) ζ ht hB hBand
      (by rwa [hRatio]) hCount v hv hvRes
  have hOff : ∀ᵐ x ∂OrbitSurface.area Δ, x∉S → (v : W) x=0 := by
    have heq : (v : W)=d • p := congrArg (d • ·) hu
    rw [heq]
    filter_upwards [Lp.coeFn_smul d p,hSupp] with x hX hOutside hx
    rw [hX]
    change d • p x=0
    rw [hOutside hx,smul_zero]
  have hEnergy : |e.val-β|≤t-s := by
    have hs : s ≤ β := by linarith only [hBand.1,le_max_left s (0:ℝ),hB]
    have ht' : β ≤ t := by linarith only [hBand.2,hB]
    exact abs_le.mpr ⟨by linarith only [he.1,ht'],by linarith only [he.2,hs]⟩
  have hState : NormalizedTransplantedK17GroundState Δ V g c β w (v : W) :=
    ⟨p,hGround,congrArg (d • ·) hu⟩
  refine ⟨S,v,φ,e,hS,hSV,hArea,hOff,v.property,hv,he,hePos,hEnergy,hφ,hNorm,hRank,?_,hVArea,hState⟩
  rwa [hRatio] at hClose

end WP.V5.Stage1.LiteralCutTransplant
