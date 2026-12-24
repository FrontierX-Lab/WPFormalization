import Papers.WP.Proof.Spectral.ActualConjugation.Spectrum
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeFunnelGraphTrial

/-! A real trial on the actual quotient yields a real nearby eigenmode
at the same real energy. Conjugation keeps the operator graph fixed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.ActualConjugation
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem conjugate_norm (u : ActualOperator.H Γ) : ‖actualConjugate Γ u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (actualConjugate Γ u)) (Lp.aestronglyMeasurable u)
  filter_upwards [actualConjugate_coe Γ u] with x hx
  rw [hx]
  exact norm_star _

/-- The exact normalized physical cutoff of the positive model ground
state is a real original L² vector. -/
theorem normalized_transplanted_K17_ground_state_real (V : Set (OrbitSurface Γ))
    (g : ℕ) (c β s : ℝ) (p : ActualOperator.H Γ)
    (h : NormalizedTransplantedK17GroundState Γ V g c β s p) :
    actualConjugate Γ p = p := by
  obtain ⟨q,hq,rfl⟩ := h
  have hQ : actualConjugate Γ q = q := by
    obtain ⟨w,_,hD,hF,_,_,u,hu,γ,hγ,χ,_,hPos,_,_,_,_,_,U,e,_,_,_,_,hf,rfl⟩ := hq
    let Δ := actualFunnelGroup w
    let : DiscreteTopology Δ := hD
    let : IsCancelSMul Δ ℍ := hF
    let f : OrbitSurface Γ → ℂ := transport e
      (fun x : U => actualFunnelRadialCutoff Δ γ hγ χ x.val • u x.val)
    have hReal (x : OrbitSurface Γ) : star (f x) = f x := by
      by_cases hx : x ∈ V
      · let y : V := ⟨x,hx⟩
        change star (f y.val) = f y.val
        dsimp only [f]
        rw [transport_on]
        have huRe : star (u (e.symm y).val) = u (e.symm y).val := by
          apply Complex.ext <;> simp [(hPos _).1]
        rw [star_smul,huRe,star_trivial]
      · dsimp only [f]
        rw [transport_off e _ hx,star_zero]
    apply Lp.ext
    filter_upwards [actualConjugate_coe Γ (hf.toLp f),hf.coeFn_toLp] with x hx hF
    rw [hx,hF,hReal]
  rw [actualConjugate_complex_smul,Complex.star_def,Complex.conj_ofReal,hQ]

/-- Taking the real part and renormalizing loses at most a factor of
two in the approximation to a real unit trial. -/
theorem actual_real_eigenmode_near_real_trial
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (lam δ : ℝ) (hδ : δ<1) (p φ : ActualOperator.H Γ)
    (hp : ‖p‖=1) (hpR : actualConjugate Γ p = p)
    (hφ : φ ∈ eigenspace (ActualOperator.laplacian Γ hG) lam)
    (hApprox : ‖p-φ‖ ≤ δ) :
    ∃ ψ : ActualOperator.H Γ, ψ ∈ eigenspace (ActualOperator.laplacian Γ hG) lam ∧
      ‖ψ‖=1 ∧ actualConjugate Γ ψ=ψ ∧ ‖p-ψ‖ ≤ 2*δ := by
  let C := actualConjugate Γ
  let E := eigenspace (ActualOperator.laplacian Γ hG) lam
  let u := (1/2 : ℝ) • (φ+C φ)
  have hC : C φ ∈ E := actual_eigenspace_conjugate Γ hG lam φ hφ
  have hE : u ∈ E := by
    change (((1/2 : ℝ) : ℂ) • (φ+C φ)) ∈ E
    exact E.smul_mem _ (E.add_mem hφ hC)
  have hReal : C u = u := by
    dsimp only [u]
    rw [map_smul,map_add,show C (C φ) = φ from actualConjugate_involutive Γ φ,add_comm (C φ) φ]
  have hConj : ‖p-C φ‖ = ‖p-φ‖ := by
    calc
      _ = ‖C (p-φ)‖ := by rw [map_sub,hpR]
      _ = _ := conjugate_norm Γ _
  have hClose : ‖p-u‖ ≤ δ := by
    have hDifference : p-u = (1/2 : ℝ) • ((p-φ)+(p-C φ)) := by dsimp only [u]; module
    rw [hDifference,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hTriangle := norm_add_le (p-φ) (p-C φ)
    rw [hConj] at hTriangle
    linarith only [hTriangle,hApprox]
  have hNorm : |‖p‖-‖u‖| ≤ ‖p-u‖ := abs_norm_sub_norm_le _ _
  have hu : 0<‖u‖ := by
    have h := (abs_le.mp (hNorm.trans hClose)).2
    rw [hp] at h
    linarith only [h,hδ]
  let r : ℝ := ‖u‖⁻¹
  let ψ := r • u
  have hψ : ψ ∈ E := by
    change ((r : ℂ) • u) ∈ E
    exact E.smul_mem _ hE
  have hψNorm : ‖ψ‖ = 1 := by
    rw [show ψ=r • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu)]
    exact inv_mul_cancel₀ hu.ne'
  have hψReal : C ψ=ψ := by
    dsimp only [ψ]
    rw [map_smul,hReal]
  have hNormError : ‖u-ψ‖ ≤ δ := by
    calc
      _ = ‖(1-r) • u‖ := by rw [sub_smul,one_smul]
      _ = |(1-r)*‖u‖| := by rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg u)]
      _ = |‖u‖-1| := by rw [sub_mul,one_mul,show r*‖u‖=1 from inv_mul_cancel₀ hu.ne']
      _ ≤ δ := by simpa only [hp,abs_sub_comm] using hNorm.trans hClose
  refine ⟨ψ,hψ,hψNorm,hψReal,?_⟩
  have hTri := norm_add_le (p-u) (u-ψ)
  rw [sub_add_sub_cancel] at hTri
  linarith only [hTri,hClose,hNormError]

/-- On a simple eigenspace, the real unit representatives differ only
by the sign on the same actual operator. -/
theorem actual_real_unit_eigenmode_eq_or_eq_neg
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (lam : ℝ)
    (hSimple : Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ hG) lam) = 1)
    (p q : ActualOperator.H Γ)
    (hp : p ∈ eigenspace (ActualOperator.laplacian Γ hG) lam)
    (hq : q ∈ eigenspace (ActualOperator.laplacian Γ hG) lam)
    (hpUnit : ‖p‖ = 1) (hqUnit : ‖q‖ = 1)
    (hpReal : actualConjugate Γ p = p) (hqReal : actualConjugate Γ q = q) :
    q = p ∨ q = -p := by
  let E := eigenspace (ActualOperator.laplacian Γ hG) lam
  let x : E := ⟨p,hp⟩
  have h₀ : p ≠ 0 := fun h => by rw [h,norm_zero] at hpUnit; exact zero_ne_one hpUnit
  have hx : x ≠ 0 := fun h => h₀ (congrArg Subtype.val h)
  obtain ⟨z,hz⟩ := exists_smul_eq_of_finrank_eq_one hSimple hx ⟨q,hq⟩
  have hScale : z • p = q := congrArg Subtype.val hz
  have hStar : star z = z := by
    have h := congrArg (actualConjugate Γ) hScale
    rw [actualConjugate_complex_smul,hpReal,hqReal] at h
    exact smul_left_injective ℂ h₀ (h.trans hScale.symm)
  have hi := congrArg Complex.im hStar
  simp only [Complex.star_def,Complex.conj_im] at hi
  have hIm : z.im = 0 := by linarith only [hi]
  have hReal : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hIm]
  have hNorm : ‖z‖ = 1 := by rwa [←hScale,norm_smul,hpUnit,mul_one] at hqUnit
  rw [hReal,Complex.norm_real,Real.norm_eq_abs] at hNorm
  by_cases hs : 0 ≤ z.re
  · rw [abs_of_nonneg hs] at hNorm
    left
    rw [hReal,hNorm,Complex.ofReal_one,one_smul] at hScale
    exact hScale.symm
  · rw [abs_of_neg (lt_of_not_ge hs)] at hNorm
    have hs' : z.re = -1 := by linarith only [hNorm]
    right
    rw [hReal,hs',Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul] at hScale
    exact hScale.symm

end WP.V5.Stage1.LiteralCutTransplant
