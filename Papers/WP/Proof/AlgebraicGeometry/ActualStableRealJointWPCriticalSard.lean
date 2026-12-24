import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalSites

/-! Critical values are null, including all lifts of every marked fibre. -/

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

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}


open SmoothCurves

variable (J : Identification g C)
  (α : Index (families hr) → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
local notation "Γ₀" => MappingClass P M

theorem cuff_sard (i : Idx) (w : V → X₀) (b : Γ₀)
    (hp : ∀ y ∈ smoothOpen hr i, 0 ≤ liouville (α i y)) :
    ∀ᵐ z : V, ∀ y ∈ cuffSite (hr := hr) F C J α i w, y ∈ smoothOpen hr i →
      coordinates F C w b y = z → liouville (α i y) ≠ 0 := by
  let f := coordinates F C w b
  let S := {y | y ∈ cuffSite (hr := hr) F C J α i w ∧ y ∈ smoothOpen hr i ∧
    liouville (α i y) = 0}
  have hn : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ f)
    · intro y hy
      exact ((hy.1.2 b).1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    intro y hy
    by_contra hrank
    obtain ⟨A,_,hc,ha⟩ := cuff_regular_of_rank F (m := BorderedWP.move P L C b ∘ w)
      (hy.1.2 b).1 _ (hy.1.2 b).2 (hp y hy.2.1) hrank
    exact right_ne_zero_of_mul ((signed_jacobian hc ha).trans_ne one_ne_zero) hy.2.2
  have hs' : ∀ᵐ z : V, z ∉ f '' S := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact hn
  filter_upwards [hs'] with z hz
  intro y hy hs he hl
  exact hz ⟨y,⟨hy,hs,hl⟩,he⟩

theorem critical_free [Countable (MappingClass P M)] (h : CuffSites (hr := hr) F C J α)
    (hp : ∀ i, ∀ y ∈ smoothOpen hr i, 0 ≤ liouville (α i y)) : J.GoodFibres hr F α := by
  intro i
  by_cases he : (smoothOpen hr i).Nonempty
  case neg =>
    exact Eventually.of_forall fun _ _ _ y hy => (he ⟨y,hy⟩).elim
  obtain ⟨y₀,hy₀⟩ := he
  have : Nonempty (V → X₀) := ⟨(h i y₀ hy₀).choose⟩
  obtain ⟨f,S,_,hs,_,hu⟩ := split_patches (cuffSite (hr := hr) F C J α i)
    _ (smooth_open hr i).measurableSet (fun y hy =>
      ⟨(h i y hy).choose,(h i y hy).choose_spec.2⟩)
  have hall : ∀ᵐ z : V, ∀ k : ℕ, ∀ b : Γ₀, ∀ y ∈ S k, y ∈ smoothOpen hr i →
      coordinates F C (f k) b y = z → liouville (α i y) ≠ 0 := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun b => ?_
    filter_upwards [cuff_sard (hr := hr) F C J α i (f k) b (hp i)] with z hz
    exact fun y hy => hz y (hs k hy)
  filter_upwards [hall] with z hz
  intro r hr' y hy _ hq
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show y ∈ ⋃ k, S k from hu.symm ▸ hy)
  obtain ⟨_,hw⟩ := (hs k hk).1
  obtain ⟨b,hb⟩ := (C.orbit_fibres _ _).mp (hw.symm.trans hq)
  exact hz k b y hk hy ((congrArg (coords F) hb).trans hr')

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
