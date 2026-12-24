import Papers.WP.Proof.Spectral.OperatorFormCore.HighEnergyBoundedInverse
import Papers.WP.Proof.Spectral.OperatorFormCore.RealSpectrumReciprocal
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! Inversion on the genuine orthogonal complement of the low point
spectrum of a nonnegative closed self-adjoint partial operator. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped Topology

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem mem_eigenspace_of_reciprocal_eigenvector
    (A : H →ₗ.[ℂ] H) (R : H →L[ℂ] H)
    (hRight : ∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ + R y = y)
    {r : ℝ} (hr : r ≠ 0) {u : H} (hu : R u = (r : ℂ) • u) :
    u ∈ eigenspace A (r⁻¹ - 1) := by
  obtain ⟨hDom, hEval⟩ := hRight u
  let v : A.domain := ⟨R u, hDom⟩
  let w : A.domain := (r : ℂ)⁻¹ • v
  have hrC := Complex.ofReal_ne_zero.mpr hr
  have hW : (w : H) = u := by
    change (r : ℂ)⁻¹ • R u = u
    rw [hu, smul_smul, inv_mul_cancel₀ hrC, one_smul]
  have hV : A v = u - (v : H) := eq_sub_of_add_eq hEval
  have hEvalW : A w = ((r⁻¹ - 1 : ℝ) : ℂ) • u := by
    change A.toFun ((r : ℂ)⁻¹ • v) = _
    rw [map_smul, show A.toFun v = u - (v : H) from hV,
      show (v : H) = (r : ℂ) • u from hu, smul_sub, smul_smul, inv_mul_cancel₀ hrC,
      ← sub_smul, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one]
  refine (mem_eigenspace_iff A _ _).mpr ⟨hW ▸ w.property, ?_⟩
  rw [show (⟨u, hW ▸ w.property⟩ : A.domain) = w from Subtype.ext hW.symm]
  exact hEvalW

/-- Below a real essential gap, the exact complement of the kernel and
all the positive eigenvalues through (t) has bounded inverse with norm
strictly below (1/t). -/
theorem exists_actual_inverse_above_low_eigenspaces
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (t τ : ℝ) (ht : 0 < t) (htτ : t < τ) (hEss : essentialRealSpectrum A ∩ Iio τ = ∅) :
    ∃ c : ℝ, 0 < c ∧ c < t⁻¹ ∧
      ∀ u : H, u ∈ A.kerᗮ →
        (∀ lam ∈ Ioc 0 t, u ∈ (eigenspace A lam)ᗮ) →
        ∃ v : A.domain, A v = u ∧ ‖(v : H)‖ ≤ c * ‖u‖ := by
  classical
  obtain ⟨w, htw, hwτ, hwGap⟩ := exists_realSpectrum_gap_above_below_essential A hA hClosed
    hPos t τ ht.le htτ hEss
  have hw : 0 < w := ht.trans htw
  obtain ⟨R, hRight, hLeft, hR, hSpec⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hPos
  let a := (w + 1)⁻¹
  let b := (t + 1)⁻¹
  have ha₀ : 0 < a := inv_pos.mpr (by linarith)
  have hb₀ : 0 < b := inv_pos.mpr (by linarith)
  have hab : a < b := (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hb₁ : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let eigenParameter (r : ℝ) := r⁻¹ - 1
  have hRecip (r : ℝ) : (eigenParameter r + 1)⁻¹ = r := by dsimp only [eigenParameter]; rw [sub_add_cancel, inv_inv]
  have hRplus (r : ℝ) (hr : 0 < r) : eigenParameter r + 1 ≠ 0 := by
    dsimp only [eigenParameter]
    rw [sub_add_cancel]
    exact inv_ne_zero hr.ne'
  have hLam (r : ℝ) (hr : 0 < r) (h : r ∈ spectrum ℝ R) :
      eigenParameter r ∈ realSpectrum A := by
    rw [mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft _ (hRplus r hr), hRecip]
    exact h
  have hLower (r : ℝ) (hr : 0 < r) (h : r ≤ 1) : 0 ≤ eigenParameter r := by
    have hi : 1 ≤ r⁻¹ := by simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hr).mpr h
    exact sub_nonneg.mpr hi
  have hUpper (r : ℝ) (hr : 0 < r) (h : b ≤ r) : eigenParameter r ≤ t := by
    have hi := (inv_le_inv₀ hr hb₀).mpr h
    have hh : r⁻¹ ≤ t + 1 := by simpa only [b, inv_inv] using hi
    dsimp only [eigenParameter]
    linarith
  have hGap (r : ℝ) (hr : r ∈ spectrum ℝ R) : r ≤ a ∨ b ≤ r := by
    by_contra! h
    have hr₀ := ha₀.trans h.1
    have hLt : eigenParameter r < w := by
      have hh := (inv_lt_inv₀ hr₀ ha₀).mpr h.1
      have hi : r⁻¹ < w + 1 := by simpa only [a, inv_inv] using hh
      dsimp only [eigenParameter]
      linarith
    have hGt : t < eigenParameter r := by
      have hh := (inv_lt_inv₀ hb₀ hr₀).mpr h.2
      have hi : t + 1 < r⁻¹ := by simpa only [b, inv_inv] using hh
      dsimp only [eigenParameter]
      linarith
    have hWindow : eigenParameter r ∈ realSpectrum A ∩ Ioo t w := ⟨hLam r hr₀ hr,hGt,hLt⟩
    rw [hwGap] at hWindow
    exact hWindow
  let S := spectrum ℝ R ∩ Ici b
  have hS : S.Finite := by
    have hf := finite_nonnegative_realSpectrum_window_below_essential A hA hClosed hPos t τ htτ hEss
    refine (hf.image (fun x => (x+1)⁻¹)).subset ?_
    intro r hr
    have hr₀ : 0 < r := hb₀.trans_le hr.2
    exact ⟨eigenParameter r, ⟨hLam r hr₀ hr.1, hLower r hr₀ (hSpec hr.1).2, hUpper r hr₀ hr.2⟩, hRecip r⟩
  obtain ⟨B, hNorm, hInv⟩ := exists_highEnergy_bounded_inverse R hR a b ha₀.le hab hb₁
    hSpec hGap hS.toFinset (fun r => hS.mem_toFinset)
  have hCoeff : a / (1-a) = w⁻¹ := by
    dsimp only [a]
    have hne : w + 1 ≠ 0 := by positivity
    field_simp [hw.ne', hne]
    ring
  refine ⟨w⁻¹, inv_pos.mpr hw, (inv_lt_inv₀ hw ht).mpr htw, ?_⟩
  intro u hKer hOrth
  have hu (r : ℝ) (hr : r ∈ hS.toFinset) (v : H) (hv : R v = (r : ℂ) • v) : inner ℂ v u = 0 := by
    have hrS := hS.mem_toFinset.mp hr
    have hr₀ := hb₀.trans_le hrS.2
    have hEig := mem_eigenspace_of_reciprocal_eigenvector A R hRight hr₀.ne' hv
    change v ∈ eigenspace A (eigenParameter r) at hEig
    have h0 := hLower r hr₀ (hSpec hrS.1).2
    by_cases hZero : eigenParameter r = 0
    · rw [hZero, show eigenspace A 0 = A.ker by simp [eigenspace, LinearPMap.ker]] at hEig
      exact (A.ker.mem_orthogonal u).mp hKer v hEig
    · have hWin : eigenParameter r ∈ Ioc 0 t := ⟨lt_of_le_of_ne h0 (Ne.symm hZero), hUpper r hr₀ hrS.2⟩
      exact ((eigenspace A (eigenParameter r)).mem_orthogonal u).mp (hOrth _ hWin) v hEig
  obtain ⟨hDom, hEval⟩ := hRight (B u)
  refine ⟨⟨R (B u), hDom⟩, (eq_sub_of_add_eq hEval).trans (hInv u hu), ?_⟩
  change ‖(R * B) u‖ ≤ w⁻¹ * ‖u‖
  rw [hCoeff] at hNorm
  exact ((R * B).le_opNorm u).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

end WP.V5.Spectral.OperatorFormCore
