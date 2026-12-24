import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermMatch

/-! Change of variables for the cut density in the finite total-space atlas. -/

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

def disk (i : α) (l : Fin T.size) : Density.Disk (L) U i l where
  change := δ i l
  holomorphic := fun _ hz => (((h i).disk).holomorphic (D l) hz).1.differentiableAt
  left := (h i).left hT l (U.cover.wt l)
  right := (h i).right hT l ((L).cover.wt i)
  cl := (h i).full.readAcross_continuous (D l) (B i).pad (B i).larger
    (U.cover.continuous l) (U.cover.compact l) (hc.1 l)
  cr := (hT.fullDisk l).readAcross_continuous (h i).disk (T.disk l).pad (T.disk l).pad_lt
    ((L).cover.continuous i) ((L).cover.compact i) (inner_support B f hf y i)
  from_left := fun _ hw ht => (h i).left_mem hT l _
    (inner_support B f hf y i (subset_tsupport _ hw)) ht
  from_right := fun _ hw ht => (h i).right_mem hT l _ (hc.1 l (subset_tsupport _ hw)) ht
  read := fun _ hz => (h i).read hT l _ _ hz
  scalar := by
    intro z hw ht
    have he' := hm i l z ((h i).left_mem hT l _
      (inner_support B f hf y i (subset_tsupport _ hw)) ht)
    exact ⟨he'.1, he'.2.1⟩
  form := fun z hw ht => (hm i l z ((h i).left_mem hT l _
    (inner_support B f hf y i (subset_tsupport _ hw)) ht)).2.2.1

def coord (i : α) (l : Fin T.size) :
    Coordinate ((L).cover.wt i) (U.cover.wt l)
      (fun z => (B i).weight (y, z) * (L).value i z)
      (fun z => ρ l z * U.value l z) where
  change := δ i l
  differentiable := (disk hT U ρ B f hf h hc hm i l).holomorphic
  left := (h i).left hT l (U.cover.wt l)
  right := (h i).right hT l ((L).cover.wt i)
  cl := (disk hT U ρ B f hf h hc hm i l).cl
  cr := (disk hT U ρ B f hf h hc hm i l).cr
  from_left := (disk hT U ρ B f hf h hc hm i l).from_left
  from_right := (disk hT U ρ B f hf h hc hm i l).from_right
  read := (disk hT U ρ B f hf h hc hm i l).read
  density := by
    intro z hz hw ht
    have hv : (L).value i z = |(fderiv ℝ (δ i l) z).det| * U.value l ((δ i l) z) :=
      (disk hT U ρ B f hf h hc hm i l).coordinate.density z hz hw ht
    rw [hv, (hm i l z hz).2.2.2, mul_left_comm]

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
