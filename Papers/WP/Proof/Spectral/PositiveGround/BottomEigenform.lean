import Math.Analysis.HilbertForms.SymmetricFormLimit
import Papers.WP.Proof.Spectral.OperatorFormCore.RealSpectrumReciprocal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! A closed nonnegative operator's actual Rayleigh lower bound obtained
from the norm and positive quadratic form of its literal shifted inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.PositiveGround

open WP.Analysis

open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.OperatorFormCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_apply_sq_le_of_positive_map (R : H →L[ℂ] H) (hPos : R.IsPositive) (y : H) :
    ‖R y‖ ^ 2 ≤ ‖R‖ * (inner ℂ y (R y)).re := by
  let S : Submodule ℂ H := ⊤
  let B : S →ₗ[ℂ] H := R.toLinearMap.comp S.subtype
  let v : S := ⟨y,Submodule.mem_top⟩
  let w : S := ⟨R y,Submodule.mem_top⟩
  have hs : ∀ v w : S, inner ℂ (v : H) (B w) = inner ℂ (B v) (w : H) :=
    fun v w => (hPos.inner_left_eq_inner_right v.val w.val).symm
  have hn : ∀ v : S, 0 ≤ (inner ℂ (v : H) (B v)).re := fun v =>
    hPos.re_inner_nonneg_right v.val
  have hB := symmetric_form_real_schwarz S B hs hn v w
  change (inner ℂ y (R (R y))).re ^ 2 ≤
    (inner ℂ y (R y)).re * (inner ℂ (R y) (R (R y))).re at hB
  have hSelf : (inner ℂ (R y) (R y)).re = ‖R y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (R y)
  rw [← hPos.inner_left_eq_inner_right y (R y), hSelf] at hB
  have hUpper : (inner ℂ (R y) (R (R y))).re ≤ ‖R‖ * ‖R y‖ ^ 2 := by
    calc
      _ ≤ ‖inner ℂ (R y) (R (R y))‖ := Complex.re_le_norm _
      _ ≤ ‖R y‖ * ‖R (R y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖R y‖ * (‖R‖ * ‖R y‖) :=
        mul_le_mul_of_nonneg_left (R.le_opNorm (R y)) (norm_nonneg _)
      _ = _ := by ring
  by_cases he : R y = 0
  · simp [he]
  have hp : 0 < ‖R y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  apply (le_of_mul_le_mul_right _ hp)
  calc
    _ ≤ (inner ℂ y (R y)).re * (inner ℂ (R y) (R (R y))).re := by
      simpa [pow_two] using hB
    _ ≤ (inner ℂ y (R y)).re * (‖R‖ * ‖R y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hUpper (hPos.re_inner_nonneg_right y)
    _ = _ := by ring

theorem actual_spectralBottom_mul_norm_sq_le [Nontrivial H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hP : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re) (u : A.domain) :
    sInf (realSpectrum A) * ‖(u : H)‖ ^ 2 ≤ (inner ℂ (u : H) (A u)).re := by
  obtain ⟨R,hRight,hLeft,hR,_⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hP
  have hRpos : R.IsPositive := (ContinuousLinearMap.isPositive_def').mpr ⟨hR,fun y => by
    obtain ⟨hy,he⟩ := hRight y
    change 0 ≤ (inner ℂ (R y) y).re
    have hSelf : (inner ℂ (R y) (R y)).re = ‖R y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (R y)
    calc
      0 ≤ (inner ℂ (R y) (A ⟨R y,hy⟩ + R y)).re := by
        rw [inner_add_right, Complex.add_re, hSelf]
        exact add_nonneg (hP ⟨R y,hy⟩) (sq_nonneg _)
      _ = _ := by rw [he]⟩
  have hRnorm : 0 < ‖R‖ := by
    apply norm_pos_iff.mpr
    intro hZero
    obtain ⟨y,hy⟩ := exists_ne (0 : H)
    obtain ⟨hyR,he⟩ := hRight y
    have hz : R y = 0 := by rw [hZero]; rfl
    have hu : (⟨R y,hyR⟩ : A.domain) = 0 := Subtype.ext hz
    rw [hu, LinearPMap.map_zero, hz, add_zero] at he
    exact hy he.symm
  have hSpec : (‖R‖ : ℝ) ∈ spectrum ℝ R :=
    CStarAlgebra.norm_mem_spectrum_of_nonneg R
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hRpos)
  let m := ‖R‖⁻¹ - 1
  have hm' : m + 1 = ‖R‖⁻¹ := sub_add_cancel _ _
  have hm : m + 1 ≠ 0 := hm'.trans_ne (inv_ne_zero hRnorm.ne')
  have hLeast : IsLeast (realSpectrum A) m := by
    refine ⟨(mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft m hm).mpr
      (by simpa only [hm',inv_inv] using hSpec),?_⟩
    intro t ht
    have ht₀ : 0 ≤ t := nonnegative_selfAdjoint_realSpectrum_subset A hA hClosed hP ht
    have hPlus : 0 < t + 1 := by linarith only [ht₀]
    have hts := (mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft t hPlus.ne').mp ht
    have hBound : (t + 1)⁻¹ ≤ ‖R‖ := by
      simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hPlus.le)] using
        spectrum.norm_le_norm_of_mem hts
    have hh := (inv_le_inv₀ hRnorm (inv_pos.mpr hPlus)).2 hBound
    rw [inv_inv] at hh
    dsimp only [m]
    linarith
  have hU := norm_apply_sq_le_of_positive_map R hRpos (A u + (u : H))
  have hSelf : (inner ℂ (u : H) (u : H)).re = ‖(u : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (u : H)
  have hSym : (inner ℂ (A u) (u : H)).re = (inner ℂ (u : H) (A u)).re :=
    inner_re_symm (𝕜 := ℂ) (A u) (u : H)
  rw [hLeft, inner_add_left, Complex.add_re, hSym, hSelf] at hU
  have hh : ‖(u : H)‖ ^ 2 / ‖R‖ ≤ (inner ℂ (u : H) (A u)).re + ‖(u : H)‖ ^ 2 :=
    (div_le_iff₀ hRnorm).2 (by simpa [mul_comm] using hU)
  rw [hLeast.csInf_eq]
  dsimp only [m]
  rw [div_eq_mul_inv] at hh
  linarith only [hh]

end WP.V5.Spectral.PositiveGround

end

/-! An ambient limit of genuine bottom-energy representatives is in the
actual eigenspace of the original self-adjoint partial operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter LinearPMap
open scoped Topology ComplexConjugate

namespace WP.V5.Spectral.PositiveGround

open WP.Analysis

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_eigenspace_of_bottom_form_limit [Nontrivial H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hP : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (v : ℕ → A.domain) (u : H) (hMass : Tendsto (fun n => (v n : H)) atTop (𝓝 u))
    (hEnergy : Tendsto (fun n => (inner ℂ (v n : H) (A (v n))).re) atTop
      (𝓝 (sInf (realSpectrum A) * ‖u‖ ^ 2))) :
    u ∈ eigenspace A (sInf (realSpectrum A)) := by
  let lam := sInf (realSpectrum A)
  let B : A.domain →ₗ[ℂ] H := A.toFun - (lam : ℂ) • A.domain.subtype
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  have hSym (x y : A.domain) : inner ℂ (x : H) (B y) = inner ℂ (B x) (y : H) := by
    change inner ℂ (x : H) (A y - (lam : ℂ) • (y : H)) =
      inner ℂ (A x - (lam : ℂ) • (x : H)) (y : H)
    rw [inner_sub_right,inner_sub_left,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      hFormal x y]
  have hVal (x : A.domain) : (inner ℂ (x : H) (B x)).re =
      (inner ℂ (x : H) (A x)).re - lam * ‖(x : H)‖ ^ 2 := by
    change (inner ℂ (x : H) (A x - (lam : ℂ) • (x : H))).re = _
    have hSelf : (inner ℂ (x : H) (x : H)).re = ‖(x : H)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
    simp only [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,hSelf]
  have hPos (x : A.domain) : 0 ≤ (inner ℂ (x : H) (B x)).re := by
    rw [hVal]
    exact sub_nonneg.mpr (actual_spectralBottom_mul_norm_sq_le A hA hClosed hP x)
  have hQ : Tendsto (fun n => (inner ℂ (v n : H) (B (v n))).re) atTop (𝓝 0) := by
    change Tendsto (fun n => (inner ℂ (v n : H) (A (v n))).re) atTop
      (𝓝 (lam * ‖u‖ ^ 2)) at hEnergy
    simpa only [hVal, sub_self] using hEnergy.sub ((hMass.norm.pow 2).const_mul lam)
  have hPair := inner_eq_zero_of_symmetric_form_limit A.domain B hSym hPos v u hMass hQ
  have hAdj (x : A.domain) : inner ℂ ((lam : ℂ) • u) (x : H) = inner ℂ u (A x) := by
    have h := hPair x
    change inner ℂ u (A x - (lam : ℂ) • (x : H)) = 0 at h
    rw [inner_sub_right,inner_smul_right,sub_eq_zero] at h
    rw [inner_smul_left,Complex.conj_ofReal]
    exact h.symm
  have huDom := LinearPMap.mem_adjoint_domain_of_exists (T := A) u ⟨_,hAdj⟩
  let w : A†.domain := ⟨u,huDom⟩
  have hw := A.adjoint_apply_eq hA.dense_domain w hAdj
  have hEq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hGraph : (u,(lam : ℂ) • u) ∈ A.graph := by
    rw [← hEq,← hw]
    exact A†.mem_graph w
  obtain ⟨p,hp,hAp⟩ := A.mem_graph_iff.mp hGraph
  change (p : H) = u at hp
  change A p = (lam : ℂ) • u at hAp
  refine ⟨p,LinearMap.mem_ker.mpr ?_,hp⟩
  change A p - (lam : ℂ) • (p : H) = 0
  rw [hAp,hp,sub_self]

end WP.V5.Spectral.PositiveGround

end
