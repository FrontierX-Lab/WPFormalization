import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermIntegral

/-! Change of variables for absolute vertical curvature in a fixed finite atlas. -/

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

def absCoord (i : α) (l : Fin T.size) :
    Coordinate ((L).cover.wt i) (U.cover.wt l)
      (fun z => ‖(B i).weight (y, z) * (B i).omega (y, z)‖)
      (fun z => ‖ρ l z * U.omega l z‖) :=
  {coord hT U ρ B f hf h hc hm i l with
    density := by
      intro z hz _ _
      have hw := hm i l z hz
      change ‖(B i).weight (y,z) * (B i).omega (y,z)‖ =
        |(fderiv ℝ (δ i l) z).det| * ‖ρ l ((δ i l) z) * U.omega l ((δ i l) z)‖
      rw [hw.2.2.1,hw.2.2.2,mul_left_comm,norm_mul,Real.norm_of_nonneg (abs_nonneg _)]}

def absTransfer : Transfer (L).cover U.cover
    (fun i z => ‖(B i).weight (y, z) * (B i).omega (y, z)‖)
    (fun l z => ‖ρ l z * U.omega l z‖) where
  coord := absCoord hT U ρ B f hf h hc hm
  source := by
    intro i z hz _
    have hz' := inner_support B f hf y i (subset_tsupport _ hz)
    have hg := ((h i).disk.germ z hz').1.self_of_nhds
    refine Eq.trans (Finset.sum_congr rfl ?_) (hc.sum hT ((h i).disk.point z) hg.2 hg.1)
    intro l _
    exact (h i).left_eq hT l _ hz'
  target := by
    intro l z hz hρ
    have hz' := hc.1 l (subset_tsupport _ hz)
    have hg := hT.ground l hz'
    have h₁ := hs l z hz (left_ne_zero_of_mul (norm_ne_zero_iff.mp hρ))
    refine Eq.trans (Finset.sum_congr rfl ?_)
      (partition B f hf y h _ hg.1 hg.2 h₁)
    intro i _
    exact (h i).right_eq hT l _ hz'

include hc hm hs hf in
theorem abs_integral (hρ : ∀ l, Continuous (ρ l)) :
    (∑ i, ∫ z, (B i).cutoff (f i) (y, z) * ‖(B i).weight (y, z) * (B i).omega (y, z)‖) =
      ∑ l, ∫ z, U.cover.wt l z * ‖ρ l z * U.omega l z‖ :=
  (absTransfer hT U ρ B f hf h hc hm hs).integral
    (fun i => (((B i).hw.continuous.mul (B i).ho.continuous).comp
      (continuous_const.prodMk continuous_id)).norm)
    (fun l => ((hρ l).mul (U.curvature l)).norm)
end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
