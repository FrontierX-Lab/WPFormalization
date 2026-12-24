import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWidthControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCanonicalHeight

/-! Positive invariant widths for every smooth marked chart, with uniform first-order control. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀

open Surgery

variable {κ : Type} [Fintype κ]


theorem invariant_width {m : ℕ} (W : (domains hr).FiniteCover m)
    (R : Fin m → V → ℝ) (hp : ∀ i, ∀ x ∈ smoothPart hr (W.piece i), 0 ≤ R i x)
    (hR : ∀ i, ∀ x ∈ smoothPart hr (W.piece i), ∃ C, ∀ᶠ y in 𝓝 x,
      y ∈ smoothPart hr (W.piece i) → R i y ≤ C) {a : ℝ} (ha : 0 < a) :
    ∃ (δ : Index (families hr) → ℕ → V → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ i j, Measurable (δ i j)) ∧
      (∀ i, ∀ x ∈ smoothOpen hr i, ∀ j, 0 < δ i j x ∧ δ i j x ≤ a / 2 ∧
        ContDiffAt ℝ ∞ (δ i j) x) ∧
      (∀ i, ∀ x ∈ smoothOpen hr i, Tendsto (fun j => δ i j x) atTop (𝓝[>] (0 : ℝ))) ∧
      (∀ e x, x ∈ (charts hr).C.overlap e → x ∈ smoothOpen hr ((charts hr).C.source e) →
        ∀ j, δ ((charts hr).C.source e) j x =
          δ ((charts hr).C.target e) j ((charts hr).C.arrow e x)) ∧
      ∀ b, ∀ x ∈ smoothPart hr (W.piece b), ∀ j : ℕ,
        let i := (W.piece b).target
        δ i j x * R b x ≤ a / (j + 2) ∧ ‖fderiv ℝ (δ i j) x‖ * R b x ≤ C / (j + 2) := by
  let H := Defining.height hr W
  obtain ⟨f, C, hC, hf, h, hb⟩ := controlled_taper W H R hp hR
  let k := fun j : ℕ => (a / 2) / (j + 2)
  let δ := fun i j => (smoothOpen hr i).indicator (k j • (f ∘ H.value i))
  have hk (j : ℕ) : 0 < k j := by unfold k; positivity
  have hs (i) (x) (hx : x ∈ smoothOpen hr i) : ContDiffAt ℝ ∞ (f ∘ H.value i) x :=
    hf.contDiffAt.comp x ((H.smooth i).contDiffAt ((smooth_open hr i).mem_nhds hx))
  have hh (i) (x) (hx : x ∈ smoothOpen hr i) (j) :
      δ i j =ᶠ[𝓝 x] k j • (f ∘ H.value i) :=
    ((smooth_open hr i).eventually_mem hx).mono fun y hy => indicator_of_mem hy _
  have he (i) (x) (hx : x ∈ smoothOpen hr i) (j) :
      δ i j x = k j * f (H.value i x) := (hh i x hx j).self_of_nhds
  refine ⟨δ, a / 2 * C, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply measurable_of_restrict_of_restrict_compl (smooth_open hr i).measurableSet
    · apply Continuous.measurable
      rw [← continuousOn_iff_continuous_domRestrict]
      intro x hx
      have h' : ContDiffAt ℝ ∞ (δ i j) x :=
        ((hs i x hx).const_smul (k j)).congr_of_eventuallyEq (hh i x hx j)
      exact h'.continuousAt.continuousWithinAt
    apply measurable_const'
    intro x y
    exact (indicator_of_notMem x.property _).trans (indicator_of_notMem y.property _).symm
  · intro i x hx j
    rw [he i x hx j]
    refine ⟨mul_pos (hk j) (h _).1, ?_,
      ((hs i x hx).const_smul (k j)).congr_of_eventuallyEq (hh i x hx j)⟩
    refine (mul_le_mul_of_nonneg_left (h _).2 (hk j).le).trans ?_
    unfold k
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (j : ℝ) + 2)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (half_pos ha).le
  · intro i x hx
    have ht : Tendsto k atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simp_rw [he i x hx]
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.mul_const (f (H.value i x)),
      Eventually.of_forall fun j => mul_pos (hk j) (h _).1⟩
  · intro e x h₁ h₂ j
    rw [he _ _ h₂, he _ _ ((smooth_arrow hr e h₁).mp h₂), H.invariant e x h₁ h₂]
  intro b x hx j i
  have hD := ((hs i x hx.2).differentiableAt (by simp)).hasFDerivAt.const_smul (k j)
  rw [he i x hx.2, (hh i x hx.2 j).fderiv_eq, hD.fderiv, norm_smul,
    Real.norm_of_nonneg (hk j).le, mul_assoc, mul_assoc]
  have hu := hb b x hx
  constructor
  · exact (mul_le_mul_of_nonneg_left hu.1 (hk j).le).trans_eq (by unfold k; ring)
  · exact (mul_le_mul_of_nonneg_left hu.2 (hk j).le).trans_eq (by unfold k; ring)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
