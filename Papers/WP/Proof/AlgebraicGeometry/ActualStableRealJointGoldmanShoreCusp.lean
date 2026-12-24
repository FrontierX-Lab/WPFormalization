import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreEntry

/-! The sign of an actual peripheral factor is forced by the side of its cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP.TraceCoordinates

local notation "SL₂" => SL(2, ℝ)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "dT" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "ax" => WP.Geometry.HyperbolicModel.Axial.axis

variable {Γ : SurfaceGroup} {w : PSLAxis Γ} (D₁ : CutSides w)

open WP.V5.Local.ConformalWitness.CuspDiskFamily

theorem stabilizer_column {H : CutComponent w} {s : ℝ}
    (hf : axisWall w ⊆ frontier (componentRegion w H))
    (hs : ∀ z ∈ componentRegion w H, 0 ≤ s * (D₁.normalization⁻¹ • z).re)
    {u : Deck Γ} (hu : u ∈ componentStabilizer w H) {A : SL₂}
    (ha : proj A = (proj D₁.normalization)⁻¹ * (u : PSL2) * proj D₁.normalization) :
    0 ≤ s * (A 0 0 * A 1 0) := by
  apply neg_nonpos.mp
  apply side_limit _ (-(s * (A 0 1 * A 1 1)))
  intro t
  have hm : (u : PSL2) • w.axis t ∈ closure (componentRegion w H) := by
    have he : u • componentRegion w H = componentRegion w H := hu
    have ht := frontier_subset_closure (hf (show w.axis t ∈ axisWall w from ⟨t, rfl⟩))
    have hk := image_closure_subset_closure_image
      (continuous_const_smul (u : PSL2) : Continuous (fun z : ℍ => (u : PSL2) • z))
      (mem_image_of_mem _ ht)
    change _ ∈ closure (u • componentRegion w H) at hk
    rwa [he] at hk
  have hc : IsClosed {z : ℍ | 0 ≤ s * (D₁.normalization⁻¹ • z).re} :=
    isClosed_le continuous_const (continuous_const.mul
      (UpperHalfPlane.continuous_re.comp (continuous_const_smul _)))
  have ht := closure_minimal (show componentRegion w H ⊆ _ from fun z hz => hs z hz) hc hm
  have he : A • ax t = D₁.normalization⁻¹ • ((u : PSL2) • w.axis t) := by
    change proj A • ax t = _
    rw [ha, mul_smul, mul_smul, D₁.normalizedAxis]
    rfl
  have hh : 0 ≤ s * (A • ax t).re := by rw [he]; exact ht
  have hr := div_nonneg hh (A • ax t).im_pos.le
  rw [mul_div_assoc, smul_axis_re_div_im] at hr
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

theorem cuff_side_exclusion {H : CutComponent w} {s : ℝ}
    (hf : axisWall w ⊆ frontier (componentRegion w H))
    (hs : ∀ z ∈ componentRegion w H, 0 ≤ s * (D₁.normalization⁻¹ • z).re)
    {u : Deck Γ} (hu : u ∈ componentStabilizer w H)
    (hp : IsParabolicPSL ((u : PSL2)⁻¹ * (w.deck : PSL2))) :
    ¬ IsConj (proj (unipotent s)) (u : PSL2) := by
  intro hn
  obtain ⟨g', hg⟩ := isConj_iff.mp hn
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective ((proj D₁.normalization)⁻¹ * g')
  let A := B * unipotent s * B⁻¹
  have he : proj A = (proj D₁.normalization)⁻¹ * (u : PSL2) * proj D₁.normalization := by
    rw [show proj A = _ from map_mul proj (B * unipotent s) B⁻¹, map_mul, map_inv,
      show proj B = _ from hB, ← hg]
    group
  have ht : IsParabolicPSL ((proj A)⁻¹ * proj (dT w.period)) := by
    rw [he, ← shore_frame D₁]
    convert (isParabolicPSL_conjugate_iff (proj D₁.normalization)⁻¹ _).mpr hp using 1
    group
  obtain ⟨h₀, h₁, h₂⟩ := parabolic_column B s
  have hh := parabolic_factor_entry w.period_pos A h₀ ht
  have hx : 0 ≤ s * (A 0 0 * A 1 0) := stabilizer_column D₁ hf hs hu he
  have hn : s * B 1 0 ≠ 0 := by
    intro ha
    have h : A 0 0 = 1 := by rw [h₁, mul_right_comm, ha, zero_mul, sub_zero]
    exact hh.ne' h
  rw [show A 1 0 = _ from h₂] at hx
  have hy := mul_pos (zero_lt_one.trans hh) (sq_pos_of_ne_zero hn)
  linarith only [hx, hy]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
