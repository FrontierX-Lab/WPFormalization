import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutClosing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraightening
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicConnectedRealization
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAlgebra
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNeumannGap

/-! The native M.1 statement and its reduction through the paper's
length and area inequalities. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.EndpointCuts

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "H" => nativeInternalInfimum Δ hf F hs hd z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz

/-- The geometric relative Cheeger infimum over the smooth finite cuts of
the source proof. Distances and measure are those of the original piece. -/
def smoothRelativeCheeger (G : Subgroup SL(2, ℝ))
    [DiscreteTopology G] [IsCancelSMul G ℍ] (K : Set ℍ) : ℝ≥0∞ :=
  sInf {q | ∃ D : Set (Space G K), SmoothRelativeCut G K D ∧
    0 < smallerSideArea G K D ∧
    q = relativeCutLength G K D / ENNReal.ofReal (smallerSideArea G K D)}

/-- The length condition on the actual physical boundary components. -/
def NativeBoundaryShort (δ : ℝ) : Prop :=
  ∀ k : ConnectedComponents (boundary Γ C), finiteCutBoundaryPeriod Δ F hs hd z hz k ≤ δ

/-- The short-boundary hypothesis in the native statement is exactly the
curve-length hypothesis on its canonical intrinsic piece. -/
theorem nativeBoundaryShort_iff_intrinsic_lengths (δ : ℝ) :
    NativeBoundaryShort Δ F hs hd z hz δ ↔
      let Q := IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd
      ∀ j, Q.model.curves.length (Q.boundary.curve j) ≤ δ := by
  let Q := IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd
  let e := IntrinsicBoundary.physicalIndex Δ F z hz hf hs hd
  change (∀ k, finiteCutBoundaryPeriod Δ F hs hd z hz k ≤ δ) ↔
    ∀ j, Q.model.curves.length (Q.boundary.curve j) ≤ δ
  have hPeriod (j : Fin Q.model.boundaries) : Q.model.curves.length (Q.boundary.curve j) =
      finiteCutBoundaryPeriod Δ F hs hd z hz (e j) :=
    IntrinsicBoundary.physicalCurve_period Δ F z hz hf hs hd j
  refine ⟨fun h j => (hPeriod j).trans_le (h (e j)), ?_⟩
  intro h k
  have hb := (hPeriod (e.symm k)).symm.trans_le (h (e.symm k))
  rwa [e.apply_symm_apply] at hb

/-- Lemma M.1 on the canonical actual finite cut, with the source's
geometric infimum and original weak Neumann form. -/
def FiniteCutLemmaM1 : Prop :=
  ∀ δ : ℝ, 0 < δ → NativeBoundaryShort Δ F hs hd z hz δ →
    relativeBound (ENNReal.ofReal (cutClosingLengthFactor δ)) H ≤ smoothRelativeCheeger Γ C ∧
      (δ ≤ 2 * Real.arsinh 1 →
        ∀ u ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal u ≤ H →
          originalNeumannVarianceGap Γ C hI (u ^ 2 / 144))

/-- The actual core reduction. The three inputs here are the separately
specified paper obligations, and do not occur in the final M.1 telescope. -/
theorem relative_bound_mul_smallerSideArea_le_of_geometry
    {δ : ℝ} (hδ : 0 < δ) (hshort : NativeBoundaryShort Δ F hs hd z hz δ)
    (hclose : RelativeCutClosingTarget Δ hf F hs hd z hz δ)
    (hstraight : FiniteCutStraightening Δ hf F hs hd z hz)
    (hgraph : NativeGeodesicGraphTarget Δ hf F hs hd z hz)
    {D : Set X} (hD : SmoothRelativeCut Γ C D) :
    relativeBound (ENNReal.ofReal (cutClosingLengthFactor δ)) H *
      ENNReal.ofReal (smallerSideArea Γ C D) ≤ relativeCutLength Γ C D := by
  by_cases hm : 0 < smallerSideArea Γ C D
  · by_cases hL : relativeCutLength Γ C D = ⊤
    · rw [hL]
      exact le_top
    let a := cutClosingLengthFactor δ
    let m := smallerSideArea Γ C D
    let L := (relativeCutLength Γ C D).toReal
    have ha : 0 < a := by
      have hw : 0 < cutClosingCollarWidth δ :=
        Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
      unfold a cutClosingLengthFactor
      positivity
    let err (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have herr : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hex (n : ℕ) := hclose hδ hshort D hD hL (err n) (by dsimp [err]; positivity)
    choose D' hD' _hL' hLength hArea using hex
    let L' (n : ℕ) := (relativeCutLength Γ C (D' n)).toReal
    have hLower (h : ℝ) (hh : 0 ≤ h) (hH : ENNReal.ofReal h ≤ H) :
        ENNReal.ofReal (h / (a + (a + 2) * h)) ≤
          relativeCutLength Γ C D / ENNReal.ofReal m := by
      have hgeo (n : ℕ) : h * (m - 2 * L - L' n - err n) ≤ L' n := by
        obtain ⟨E, P, hlen, harea⟩ := hstraight (D' n) (hD' n) (_hL' n)
        obtain ⟨G⟩ := hgraph E P
        have harea' : m - 2 * L - L' n - err n ≤ smallerSideArea Γ C E := by
          dsimp [m, L, L'] at *
          linarith only [harea, hArea n]
        calc
          _ ≤ h * smallerSideArea Γ C E := mul_le_mul_of_nonneg_left harea' hh
          _ ≤ P.length := threshold_mul_smallerSideArea_le_geodesic_length
            Δ hf F hs hd z hz P G hh hH
          _ ≤ L' n := hlen
      have hRatio := cut_ratio_of_surgery ha hh hm herr herr
        (Filter.Eventually.of_forall (fun n => hLength n)) (Filter.Eventually.of_forall hgeo)
      have hReal := ENNReal.ofReal_le_ofReal hRatio
      rwa [ENNReal.ofReal_div_of_pos hm, ENNReal.ofReal_toReal hL] at hReal
    have hb := relativeBound_le_of_finite_thresholds ha H
      (relativeCutLength Γ C D / ENNReal.ofReal m) hLower
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hm))
      (Or.inl ENNReal.ofReal_ne_top)).mp hb
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hm), mul_zero]
    exact bot_le

/-- The source infimum comparison is the common-cut bound applied to
every actual candidate side, including an empty internal infimum. -/
theorem m1_geometric_comparison_of_geometry
    {δ : ℝ} (hδ : 0 < δ) (hshort : NativeBoundaryShort Δ F hs hd z hz δ)
    (hclose : RelativeCutClosingTarget Δ hf F hs hd z hz δ)
    (hstraight : FiniteCutStraightening Δ hf F hs hd z hz)
    (hgraph : NativeGeodesicGraphTarget Δ hf F hs hd z hz) :
    relativeBound (ENNReal.ofReal (cutClosingLengthFactor δ)) H ≤ smoothRelativeCheeger Γ C := by
  apply le_sInf
  rintro _ ⟨D, hD, hm, rfl⟩
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hm))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
    (relative_bound_mul_smallerSideArea_le_of_geometry Δ hf F hs hd z hz
      hδ hshort hclose hstraight hgraph hD)

end WP.Spectral.RelativeGeodesic
