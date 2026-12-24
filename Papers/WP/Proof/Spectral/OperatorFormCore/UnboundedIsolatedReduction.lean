import Papers.WP.Proof.Spectral.OperatorFormCore.BoundedIsolatedSpectralProjection
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeSpectrum
import Papers.WP.Proof.Spectral.OperatorFormCore.DiscreteSpectrumBelowEssential

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology InnerProductSpace

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.FunnelSmallSpectrumProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the original partial operator domain, subtracting the bounded spectral
projection at a real isolated value factors through the original residual. -/
theorem exists_isolated_unbounded_spectral_reduction (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    {value : ℝ} (hValue : 0 ≤ value)
    (hIso : ∃ ε : ℝ, 0 < ε ∧ realSpectrum A ∩ Ioo (value - ε) (value + ε) = {value}) :
    ∃ P C : H →L[ℂ] H,
      (∀ v : H, P v ∈ eigenspace A value) ∧
      ∀ v : A.domain, (v : H) - P (v : H) = C (A v - (value : ℂ) • (v : H)) := by
  obtain ⟨R, hRight, hLeft, hR, _⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hPos
  obtain ⟨ε, hε, hIso⟩ := hIso
  let t : ℝ := (value + 1)⁻¹
  have hT : t ≠ 0 := inv_ne_zero (by positivity : 0 < value + 1).ne'
  have hAt : (-1 : ℝ) + t⁻¹ = value := by dsimp only [t]; rw [inv_inv]; ring
  have hAAt : (-1 : ℂ) + (t : ℂ)⁻¹ = (value : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv]
      using congrArg Complex.ofReal hAt
  have hRright (y : H) : ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ - (-1 : ℂ) • R y = y := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hRight y
  have hRleft (x : A.domain) : R (A x - (-1 : ℂ) • (x : H)) = (x : H) := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hLeft x
  have hMap : ContinuousAt (fun s : ℝ => -1 + s⁻¹) t :=
    continuousAt_const.add (continuousAt_id.inv₀ hT)
  have hTem : (-1 : ℝ) + t⁻¹ ∈ Ioo (value - ε) (value + ε) := by
    rw [hAt]
    exact ⟨by linarith, by linarith⟩
  have hNear : ∀ᶠ s in 𝓝 t, -1 + s⁻¹ ∈ Ioo (value - ε) (value + ε) ∧ s ≠ 0 := by
    have hNear1 : ∀ᶠ s in 𝓝 t, -1 + s⁻¹ ∈ Ioo (value - ε) (value + ε) :=
      hMap.preimage_mem_nhds (isOpen_Ioo.mem_nhds hTem)
    have hNear2 : ∀ᶠ s in 𝓝 t, s ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds (show t ∈ ({0} : Set ℝ)ᶜ from hT)
    exact hNear1.and hNear2
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hBoundIso (s : ℝ) (hs : s ∈ spectrum ℝ R) (hsI : s ∈ Ioo (t - δ) (t + δ)) : s = t := by
    have hsB : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    obtain ⟨hsValue, hs0⟩ := hBall hsB
    have hsC : (s : ℂ) ∈ spectrum ℂ R := spectrum.algebraMap_mem ℂ hs
    have hsSpec : (-1 : ℝ) + s⁻¹ ∈ realSpectrum A := by
      intro hShift
      have hRes : IsResolventAt A ((-1 : ℂ) + (s : ℂ)⁻¹) := by
        change IsResolventAt A (((-1 : ℝ) + s⁻¹ : ℝ) : ℂ) at hShift
        simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv] using hShift
      exact bounded_resolvent_inverse_notMem_spectrum A (-1) (s : ℂ)
        (Complex.ofReal_ne_zero.mpr hs0) R hRright hRleft hRes hsC
    have hy : (-1 : ℝ) + s⁻¹ ∈ realSpectrum A ∩ Ioo (value - ε) (value + ε) :=
      ⟨hsSpec, hsValue⟩
    rw [hIso, mem_singleton_iff, ← hAt] at hy
    exact inv_injective (add_left_cancel hy)
  obtain ⟨P, Q, hPQ⟩ := WP.V5.Spectral.exists_bounded_isolated_spectral_reduction R hR t δ hδ hBoundIso
  let C := (-(t : ℂ)) • (Q.comp R)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  refine ⟨P, C, ?_, ?_⟩
  · intro v
    let u := P v
    have hu := (hPQ v).1
    change R u = (t : ℂ) • u at hu
    obtain ⟨hDom, hEval⟩ := hRight u
    let w : A.domain := ⟨R u, hDom⟩
    let z : A.domain := ((t : ℂ)⁻¹) • w
    have hw : (w : H) = (t : ℂ) • u := hu
    have hz : (z : H) = u := by
      change ((t : ℂ)⁻¹) • R u = u
      rw [hu, smul_smul, inv_mul_cancel₀ htC, one_smul]
    have hAw : A w = u - (w : H) := eq_sub_of_add_eq hEval
    have htShift : (t : ℂ)⁻¹ - 1 = (value : ℂ) := by linear_combination hAAt
    have hAz : A z = (value : ℂ) • u := by
      change A.toFun (((t : ℂ)⁻¹) • w) = _
      rw [map_smul, show A.toFun w = u - (w : H) from hAw, smul_sub, hw, smul_smul,
        inv_mul_cancel₀ htC, ← sub_smul, htShift]
    change u ∈ eigenspace A value
    refine (mem_eigenspace_iff A value u).mpr ⟨hz ▸ z.property, ?_⟩
    rw [show (⟨u, hz ▸ z.property⟩ : A.domain) = z from Subtype.ext hz.symm]
    exact hAz
  · intro v
    have hCalc : R (A v - (value : ℂ) • (v : H)) =
        (v : H) - ((value : ℂ) + 1) • R (v : H) := by
      calc
        _ = R (A v + (v : H) - (((value : ℂ) + 1) • (v : H))) := by
          congr 1
          rw [add_smul, one_smul]
          abel
        _ = _ := by rw [map_sub, hLeft, map_smul]
    have hScalar : (t : ℂ) * ((value : ℂ) + 1) = 1 := by
      rw [show t = (value + 1)⁻¹ from rfl, Complex.ofReal_inv,
        Complex.ofReal_add, Complex.ofReal_one]
      have h : ((value : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < value + 1).ne'
      exact inv_mul_cancel₀ h
    calc
      (v : H) - P (v : H) = Q (R (v : H) - (t : ℂ) • (v : H)) := (hPQ _).2
      _ = C (A v - (value : ℂ) • (v : H)) := by
        change _ = (-(t : ℂ)) • Q (R (A v - (value : ℂ) • (v : H)))
        rw [hCalc, ← Q.map_smul, smul_sub, smul_smul, neg_mul, hScalar, neg_one_smul, neg_smul]
        congr 1
        abel

end WP.V5.Spectral.OperatorFormCore
