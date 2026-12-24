import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCircleSum
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Exact statement of the author-revised Lemma M.1, Step 2, on the
same actual bordered piece and the same canonical measure. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

/-- The width of the doubled collar for a boundary-length upper bound. -/
def cutClosingCollarWidth (δ : ℝ) : ℝ :=
  Real.arsinh (1 / Real.sinh (δ / 2))

/-- The coefficient of the original length in Lemma M.1, Step 2. -/
def cutClosingLengthFactor (δ : ℝ) : ℝ :=
  1 + δ / (2 * cutClosingCollarWidth δ)

/-- A true boundary circle of length `ell ≤ δ` supplies at least the
uniform width used for counting endpoints in Step 2. -/
theorem cutClosingCollarWidth_le {ell δ : ℝ} (hell : 0 < ell) (hδ : ell ≤ δ) :
    cutClosingCollarWidth δ ≤ cutClosingCollarWidth ell := by
  apply Real.arsinh_le_arsinh.mpr
  apply one_div_le_one_div_of_le
  · exact Real.sinh_pos_iff.mpr (by linarith)
  · exact Real.sinh_le_sinh.mpr (by linarith)

/-- Smooth relative cuts whose original frontier is already internal
need neither disk removal nor a strip assignment. -/
theorem smoothInternalCut_of_frontier_subset
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) {D : Set (Space Γ C)} (hD : SmoothRelativeCut Γ C D)
    (hint : frontier D ⊆ relativeInterior Γ C) :
    SmoothInternalCut Γ C D := by
  obtain ⟨hOpen, hReg, n, m, f, a, hf, ha, hff, _haa, _hfa, hFront⟩ := hD
  have hNo (j : Fin m) : False := by
    have hj : a j 0 ∈ frontier D := by
      rw [hFront]
      exact Or.inr (mem_iUnion.mpr ⟨j, mem_range_self 0⟩)
    exact (ha j).2.1 (hint hj)
  refine ⟨hOpen, hReg, n, f, hf, hff, ?_⟩
  rw [hFront]
  exact union_eq_left.mpr (fun x hx => by
    obtain ⟨j, _⟩ := mem_iUnion.mp hx
    exact (hNo j).elim)

/-- The Step 2 estimates hold with the original side when no curve
meets the physical boundary. -/
theorem close_relative_cut_of_frontier_subset
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) {D : Set (Space Γ C)} (hD : SmoothRelativeCut Γ C D)
    (hfinite : relativeCutLength Γ C D ≠ ⊤)
    (hint : frontier D ⊆ relativeInterior Γ C)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ E : Set (Space Γ C), SmoothInternalCut Γ C E ∧
      relativeCutLength Γ C E ≠ ⊤ ∧
      (relativeCutLength Γ C E).toReal ≤
        cutClosingLengthFactor δ * (relativeCutLength Γ C D).toReal + ε ∧
      smallerSideArea Γ C D - 2 * (relativeCutLength Γ C D).toReal - ε ≤
        smallerSideArea Γ C E := by
  have hw : 0 < cutClosingCollarWidth δ :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
  have hFactor : 1 ≤ cutClosingLengthFactor δ :=
    le_add_of_nonneg_right (div_nonneg hδ.le (by positivity))
  have hL : 0 ≤ (relativeCutLength Γ C D).toReal := ENNReal.toReal_nonneg
  refine ⟨D, smoothInternalCut_of_frontier_subset Γ C hD hint, hfinite, ?_, ?_⟩
  · calc
      (relativeCutLength Γ C D).toReal =
          1 * (relativeCutLength Γ C D).toReal := (one_mul _).symm
      _ ≤ cutClosingLengthFactor δ * (relativeCutLength Γ C D).toReal :=
        mul_le_mul_of_nonneg_right hFactor hL
      _ ≤ cutClosingLengthFactor δ * (relativeCutLength Γ C D).toReal + ε :=
        le_add_of_nonneg_right hε.le
  · linarith

/-- On each actual finite-cut piece, every smooth finite relative cut
admits a smooth closed internal cut with the two bounds of the revised
M.1 Step 2. Each error is bounded by the same arbitrary positive `ε`.
This is a proposition specifying the paper's geometric obligation. -/
def RelativeCutClosingTarget
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (δ : ℝ) : Prop :=
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let X := (finiteCutQuotientSurface Δ hf F hs hd z hz).Point
  0 < δ →
  (∀ k : ConnectedComponents (boundary Γ C), finiteCutBoundaryPeriod Δ F hs hd z hz k ≤ δ) →
  ∀ D : Set X, SmoothRelativeCut Γ C D → relativeCutLength Γ C D ≠ ⊤ →
    ∀ ε : ℝ, 0 < ε → ∃ E : Set X, SmoothInternalCut Γ C E ∧
      relativeCutLength Γ C E ≠ ⊤ ∧
      (relativeCutLength Γ C E).toReal ≤
        cutClosingLengthFactor δ * (relativeCutLength Γ C D).toReal + ε ∧
      smallerSideArea Γ C D - 2 * (relativeCutLength Γ C D).toReal - ε ≤
        smallerSideArea Γ C E

end WP.Spectral.RelativeGeodesic
