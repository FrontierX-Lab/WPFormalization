import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickAbsolute

/-! Uniform domination of the curvature integral by compactly supported functions. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

namespace FamilyTerm

variable {y : Model d}
    {T : System F (P.curve j y)} {R : P.Pairs} {hy : y ∈ (P j).coordinates.domain}
    {he : e = d + 1} {hY : chartAtlas Y} {hZ : chartAtlas Z}
    [Smooth (P.curve j y).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    (hT : T.RegularSlice R hy he hY hZ y)
    (U : Density.Slice (Fin T.size)) (ρ : Fin T.size → ℂ → ℝ)

local notation "D" l => RegularSlice.disk hT l

variable {α : Type} (B : α → FamilyTerm P j)
    (f : α → Point (P.family j).family.prestable.curve → ℝ)
    (hf : ∀ i, FamilyBump.SmoothOnGerms P j (f i))

variable (h : ∀ i, (B i).Valid y)
    (hc : hT.Complete U.cover.wt) (hm : ∀ i, (h i).Matches hT U ρ)

local notation "L" => Density.Slice.regular (raw B f hf) y
local notation "δ" i:max l:max => FamilySlice.change (Valid.disk (h i)) (D l)

variable [Fintype α]
    (hs : ∀ l z, U.cover.wt l z ≠ 0 → ρ l z ≠ 0 →
      ∑ i, (B i).bump.ext ((hT.disk l).point z) * f i ((hT.disk l).point z) = 1)


open MeasureTheory

theorem bounded_fibres (u : Model d × ℂ → ℝ) (hu : Continuous u)
    (hu' : HasCompactSupport u) :
    ∃ M : ℝ, ∀ w, (∫ z : ℂ, u (w, z)) ≤ M := by
  let K := Prod.snd '' tsupport u
  have hk : IsCompact K := hu'.image continuous_snd
  obtain ⟨M,hM⟩ := IsCompact.exists_bound_of_continuousOn hu' hu.continuousOn
  refine ⟨∫ _ : ℂ in K, max M 0, fun w => ?_⟩
  have hz (z) (h : z ∉ K) : u (w,z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => h ⟨(w,z),h',rfl⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrableOn_const hk.measure_lt_top.ne)
  filter_upwards with z
  by_cases h : (w,z) ∈ tsupport u
  · exact (hM _ h).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
  exact le_max_right _ _

omit [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
include hf in
theorem fixed_bound :
    ∃ M : ℝ, ∀ w : Model d,
      (∑ i, ∫ z, (B i).cutoff (f i) (w, z) * ‖(B i).weight (w, z) * (B i).omega (w, z)‖) ≤ M := by
  have hb (i : α) := bounded_fibres
    (fun w => (B i).cutoff (f i) w * ‖(B i).weight w * (B i).omega w‖)
    (((B i).cutoff_test (f i) (hf i)).smooth.continuous.mul
      ((B i).hw.continuous.mul (B i).ho.continuous).norm)
    ((B i).cutoff_test (f i) (hf i)).compact.mul_right
  choose M hM using hb
  exact ⟨∑ i, M i,fun w => Finset.sum_le_sum fun i _ => hM i w⟩
end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
