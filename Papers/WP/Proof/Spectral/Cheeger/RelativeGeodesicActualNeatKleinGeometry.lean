import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualProperArcLift
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSmoothKlein
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! The original geodesic endpoint condition in actual affine Klein coordinates. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ

private def kleinUpperExtension (z : ℂ) : ℍ := UpperHalfPlane.ofComplex (inverseKlein z)

private theorem kleinUpperExtension_klein (z : ℍ) : kleinUpperExtension (klein z) = z := by
  rw [kleinUpperExtension,inverseKlein_klein,UpperHalfPlane.ofComplex_apply]

private theorem kleinUpperExtension_mem_iff (z : ℂ) (hz : ‖z‖ < 1) :
    kleinUpperExtension z ∈ C ↔ z ∈ klein '' C := by
  constructor
  · intro hx
    have hC : ((kleinUpperExtension z : ℍ) : ℂ) = inverseKlein z :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (inverseKlein_im_pos z hz))
    have hE : kleinUpperExtension z = kleinHomeomorph.symm
        ⟨z,by simpa [mem_ball,dist_zero_right] using hz⟩ := UpperHalfPlane.coe_injective hC
    refine ⟨kleinUpperExtension z,hx,?_⟩
    rw [hE]
    exact congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  · rintro ⟨u,hu,rfl⟩
    exact (kleinUpperExtension_klein u).symm ▸ hu

private theorem kleinUpperExtension_smooth_coe (w : ℂ) (hw : ‖w‖ < 1) :
    ContDiffAt ℝ ∞ (fun z => (kleinUpperExtension z : ℂ)) w := by
  apply (actual_inverseKlein_contDiffAt w hw).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with s hs
  exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos
    (inverseKlein_im_pos s hs))

private theorem defining_function_zero_on_affine_wall
    (f : ℂ →ᴬ[ℝ] ℝ) (hF : f.contLinear ≠ 0) (ρ : ℂ → ℝ) (x : ℂ)
    (hx : f x = 0) (hρ : ContinuousAt ρ x)
    (hSame : ∀ᶠ w in 𝓝 x, f w ≤ 0 ↔ 0 ≤ ρ w) : ρ x = 0 := by
  have hρnonneg : 0 ≤ ρ x := hSame.self_of_nhds.mp hx.le
  obtain ⟨v,hv⟩ : ∃ v : ℂ, 0 < f.contLinear v := by
    obtain ⟨v,hv⟩ : ∃ v : ℂ, f.contLinear v ≠ 0 := by
      by_contra! h
      exact hF (ContinuousLinearMap.ext h)
    rcases lt_or_gt_of_ne hv with hn | hp
    · exact ⟨-v,by simpa using neg_pos.mpr hn⟩
    · exact ⟨v,hp⟩
  let L (s : ℝ) := x + s • v
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hL₀ : L 0 = x := by simp [L]
  have hTL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [← hL₀]
    exact (hL.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hρnp : ρ x ≤ 0 := by
    apply le_of_tendsto (hρ.tendsto.comp hTL)
    filter_upwards [self_mem_nhdsWithin, hTL.eventually hSame] with s hs he
    have hss : 0 < s := hs
    have hPos : 0 < f (L s) := by
      dsimp [L]
      rw [add_comm,← vadd_eq_add,f.map_vadd,vadd_eq_add,hx,add_zero]
      change 0 < f.contLinear (s • v)
      rw [map_smul,smul_eq_mul]
      exact mul_pos hss hv
    exact (not_le.mp (he.not.mp (not_le.mpr hPos))).le
  exact le_antisymm hρnp hρnonneg

/-- A smooth defining function for the same affine half-plane gives
exactly the required nonvanishing affine transverse velocity. -/
theorem derivative_ne_zero_of_common_affine_side
    (f : ℂ →ᴬ[ℝ] ℝ) (hF : f.contLinear ≠ 0) (ρ : ℂ → ℝ)
    (q : ℝ → ℂ) (t : ℝ) (h0 : f (q t) = 0)
    (hq : DifferentiableAt ℝ q t) (hρ : ContDiffAt ℝ 1 ρ (q t))
    (hSame : ∀ᶠ w in 𝓝 (q t), f w ≤ 0 ↔ 0 ≤ ρ w)
    (hNe : deriv (ρ ∘ q) t ≠ 0) : f.contLinear (deriv q t) ≠ 0 := by
  intro hD₀
  let d := deriv q t
  let L (s : ℝ) := q t + (s - t) • d
  have hEq : L t = q t := by simp [L]
  have hL : HasDerivAt L d t := by
    simpa [L,add_comm] using (((hasDerivAt_id t).sub_const t).smul_const d).add_const (q t)
  have hZeroWall (s : ℝ) : f (L s) = 0 := by
    dsimp [L]
    rw [add_comm,← vadd_eq_add,f.map_vadd,vadd_eq_add,h0,add_zero]
    change f.contLinear ((s - t) • d) = 0
    rw [map_smul,hD₀,smul_zero]
  have hE : ∀ᶠ s in 𝓝 t, ρ (L s) = 0 := by
    have hNear : Tendsto L (𝓝 t) (𝓝 (q t)) := by rw [← hEq]; exact hL.continuousAt.tendsto
    have hSmooth := hρ.eventually (by simp)
    filter_upwards [hNear.eventually (eventually_eventually_nhds.2 hSame), hNear.eventually hSmooth] with s hs hh
    have hS : ∀ᶠ w in 𝓝 (L s), f w ≤ 0 ↔ 0 ≤ ρ w := hs
    exact defining_function_zero_on_affine_wall f hF ρ (L s) (hZeroWall s)
      hh.continuousAt hS
  have hρD := (hρ.differentiableAt (by simp)).hasFDerivAt
  have hqD := hρD.comp_hasDerivAt t hq.hasDerivAt
  have hρD' : HasFDerivAt ρ (fderiv ℝ ρ (q t)) (L t) := hEq.symm ▸ hρD
  have hLD := hρD'.comp_hasDerivAt t hL
  have he : (ρ ∘ L) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := hE
  apply hNe
  rw [hqD.deriv,← hLD.deriv,he.deriv_eq,deriv_const]

/-- The original transverse endpoint has a nonzero affine derivative
in its actual Klein half-plane chart. -/
theorem actual_neat_lift_affine_transverse
    (hInv : Invariant Γ C) (p : ℝ → OrbitSurface Γ) (Q : C(ℝ, ℍ)) (t : ℝ)
    (hP : p =ᶠ[𝓝 t] π ∘ Q) (hQ : ContDiffAt ℝ ∞ (fun s => (Q s : ℂ)) t)
    (hReg : deriv (fun s => (Q s : ℂ)) t ≠ 0) (hTrans : orbitCurveTransverseAt Γ C p t)
    (f : ℂ →ᴬ[ℝ] ℝ) (hF : f.contLinear ≠ 0) (h0 : f (klein (Q t)) = 0)
    (hHalf : ∀ᶠ w in 𝓝 (klein (Q t)), w ∈ klein '' C ↔ f w ≤ 0) :
    f.contLinear (deriv (fun s => klein (Q s)) t) ≠ 0 := by
  obtain ⟨v,ρ,hv,hvD,hρD,_,hρSide,hρNe⟩ := hTrans
  have hvC : ContinuousAt v t := UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
    hvD.continuousAt
  obtain ⟨γ,hγ⟩ := continuous_orbit_lift_eventually_eq_deck_local p Q t hP v hvC hv
  let x := klein (Q t)
  let M (w : ℂ) : ℍ := (γ⁻¹ : Γ) • kleinUpperExtension w
  have hM (s : ℝ) : M (klein (Q s)) = (γ⁻¹ : Γ) • Q s := by
    dsimp [M]
    rw [kleinUpperExtension_klein]
  have hxM : M x = v t := by
    change M (klein (Q t)) = v t
    rw [hM,← hγ.eq_of_nhds,inv_smul_smul]
  have hMC : ContDiffAt ℝ ∞ (fun w => (M w : ℂ)) x :=
    contDiffAt_moebius_curve ((γ⁻¹ : Γ) : SL(2, ℝ))
      (kleinUpperExtension_smooth_coe x (klein_norm_lt_one (Q t)))
  have hMCont : ContinuousAt M x := UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
    hMC.continuousAt
  let g (w : ℂ) := ρ (M w)
  have hρM : ContDiffAt ℝ ∞ ρ (M x : ℂ) := by rw [hxM]; exact hρD
  have hG : ContDiffAt ℝ 1 g x :=
    (hρM.comp x hMC).of_le (by simp)
  have hS : ∀ᶠ w in 𝓝 x, f w ≤ 0 ↔ 0 ≤ g w := by
    have hKlein : ∀ᶠ w in 𝓝 x, ‖w‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (klein_norm_lt_one (Q t))
    have hρTransport : Tendsto M (𝓝 x) (𝓝 (v t)) := hxM ▸ hMCont.tendsto
    filter_upwards [hHalf,hKlein,hρTransport.eventually hρSide] with w hw hBall hR
    have hPhys : kleinUpperExtension w ∈ C ↔ M w ∈ C := by
      constructor
      · exact hInv (γ⁻¹) _
      · intro hm
        have h := hInv γ _ hm
        simpa [M] using h
    exact hw.symm.trans ((kleinUpperExtension_mem_iff w hBall).symm.trans (hPhys.trans hR))
  have hEq : (g ∘ fun s => klein (Q s)) =ᶠ[𝓝 t] (fun s => ρ (v s : ℂ)) := by
    filter_upwards [hγ] with s hs
    change ρ (M (klein (Q s))) = ρ (v s : ℂ)
    rw [hM,← hs,inv_smul_smul]
  exact derivative_ne_zero_of_common_affine_side f hF g (fun s => klein (Q s)) t h0
    ((actual_klein_curve_smooth_regular_at Q t hQ hReg).1.differentiableAt (by simp))
    hG hS (hEq.deriv_eq.symm ▸ hρNe)

end WP.Spectral.RelativeGeodesic
