import Papers.WP.Proof.Spectral.CriticalMatching.Projection.ProjectionResidual
import Papers.WP.Proof.Spectral.FixedEnergy.DisjointTrialCount

/-! Orthogonal decomposition for the actual dual form, proved directly
from its defining supremum over the same operator domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Stage1.FixedEnergy WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
local notation "H" => ActualPDE.L2Space Γ
local notation "A" => ActualOperator.laplacian Γ hG
local notation "E" => energy Γ hG

/-- Inserting an actual operator-domain vector orthogonal to the remaining
vector in the energy pairing gives the diagonal upper bound, and both
terms are bounded by the sum's energy. -/
theorem actual_form_diagonal_of_domain (x : H) (w : (ActualOperator.laplacian Γ hG).domain)
    (horth : inner ℂ x (A w) = 0) :
    E (x + (w : H)) ≤ E x + E (w : H) ∧
    E x ≤ E (x + (w : H)) ∧ E (w : H) ≤ E (x + (w : H)) := by
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hform := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hself] at hform
  let q := (inner ℂ (w : H) (A w)).re
  have hq : 0 ≤ q := ActualOperator.laplacian_nonnegative Γ hG w
  let test (u : H) (v : (ActualOperator.laplacian Γ hG).domain) : ℝ :=
    2 * (inner ℂ u (A v)).re - (inner ℂ (v : H) (A v)).re
  have hRe (r : (ActualOperator.laplacian Γ hG).domain) :
      (inner ℂ (r : H) (A w)).re = (inner ℂ (w : H) (A r)).re := by
    rw [← hform r w]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hShift (r : (ActualOperator.laplacian Γ hG).domain) :
      test (x + (w : H)) (w + r) = test x r + q := by
    dsimp only [test,q]
    simp only [LinearPMap.map_add,Submodule.coe_add,inner_add_left,inner_add_right,
      horth,Complex.add_re,zero_add]
    linarith [hRe r]
  have hTest (u : H) (v : (ActualOperator.laplacian Γ hG).domain) :
      ENNReal.ofReal (test u v) ≤ E u :=
    le_iSup_of_le v le_rfl
  have hw : E (w : H) = ENNReal.ofReal q := domain_energy_eq Γ hG w
  refine ⟨?_,?_,?_⟩
  · apply iSup_le
    intro v
    change ENNReal.ofReal (test (x + (w : H)) v) ≤ _
    rw [show v = w + (v - w) from (add_sub_cancel _ _).symm, hShift (v-w), hw]
    exact ENNReal.ofReal_add_le.trans (add_le_add (hTest x _) le_rfl)
  · apply iSup_le
    intro v
    change ENNReal.ofReal (test x v) ≤ _
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hq)).trans
      (hShift v ▸ hTest (x + (w : H)) (w+v))
  · have hz : test x (0 : (ActualOperator.laplacian Γ hG).domain) = 0 := by
      simp [test, LinearPMap.map_zero]
    have he := hTest (x + (w : H)) (w+0)
    rw [hShift,hz,zero_add] at he
    exact hw.trans_le he

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The true finite positive window has its literal Rayleigh bound. -/
theorem actual_window_form_le (t : ℝ) (ht : 0 ≤ t) (u : H) (hu : u ∈ actualWindowSpace Γ hG t) :
    E u ≤ ENNReal.ofReal (t * ‖u‖ ^ 2) := by
  classical
  let sf := actualWindowEnergies_finite Γ hG t
  let eig (e : ActualOperator.LowEnergy) := eigenspace A e.val
  have hs : ∀ e, e ∈ sf.toFinset ↔ e ∈ actualWindowEnergies Γ hG t :=
    fun _ => sf.mem_toFinset
  rw [actualWindowSpace_eq_finset_sup Γ hG t sf.toFinset hs] at hu
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hform := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hself] at hform
  have hp (e : ActualOperator.LowEnergy) (s : Finset ActualOperator.LowEnergy) (he : e ∉ s) :
      Submodule.IsOrtho (s.sup eig) (eig e) := by
    rw [Finset.sup_eq_iSup]
    simp only [Submodule.isOrtho_iSup_left]
    intro d hd
    exact partial_eigenspaces_orthogonal A hform d.val e.val
      (fun h => he ((Subtype.ext h : d = e) ▸ hd))
  suffices h : ∀ (s : Finset ActualOperator.LowEnergy), (∀ e ∈ s, e.val ≤ t) →
      ∀ (v : H), v ∈ s.sup eig → E v ≤ ENNReal.ofReal (t * ‖v‖ ^ 2) by
    exact h sf.toFinset (fun e he => ((hs e).mp he).2.1) u hu
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ u hu
    have h0 : u = 0 := by simpa using hu
    rw [h0,energy_zero_of_nonnegative Γ hG (ActualOperator.laplacian_nonnegative Γ hG)]
    exact bot_le
  | @insert e s he ih =>
    intro hsmall u hu
    rw [Finset.sup_insert,sup_comm,Submodule.mem_sup] at hu
    obtain ⟨x,hx,y,hy,rfl⟩ := hu
    obtain ⟨hdy,hAy⟩ := (mem_eigenspace_iff A e.val y).mp hy
    let w : (ActualOperator.laplacian Γ hG).domain := ⟨y,hdy⟩
    have hexy : inner ℂ x y = 0 := (Submodule.isOrtho_iff_inner_eq.mp (hp e s he)) x hx y hy
    have hAx : inner ℂ x (A w) = 0 := by
      rw [hAy, inner_smul_right,hexy,mul_zero]
    have hY : E y = ENNReal.ofReal (e.val * ‖y‖ ^ 2) := by
      rw [show y = (w : H) from rfl,domain_energy_eq Γ hG w]
      change ENNReal.ofReal (inner ℂ y (A w)).re = _
      rw [hAy,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
        sub_zero]
      rw [show (inner ℂ y y).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]
    have hNorm : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hexy
    have hxUpper := ih (fun d hd => hsmall d (Finset.mem_insert_of_mem hd)) x hx
    have hyUpper : E y ≤ ENNReal.ofReal (t * ‖y‖ ^ 2) := by
      rw [hY]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hsmall e (Finset.mem_insert_self _ _)) (sq_nonneg _))
    calc
      E (x+y) ≤ E x + E y := (actual_form_diagonal_of_domain Γ hG x w hAx).1
      _ ≤ _ + _ := add_le_add hxUpper hyUpper
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),hNorm,mul_add]

end WP.V5.Spectral.ShortPantsResidual
