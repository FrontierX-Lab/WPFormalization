import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageCompare
/-! Noncentral points of an isolated comparison disk avoid all marked sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y)

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p

open Fibre.System

variable {x : Model d} (s : Model d → Point (pt B))
    (hs : s x ≫ p = (P j).coordinates.point x)
    {j' : Index Y} {x' : Model d} (α : P.curve j' x' ⟶ P.curve j x)
    (T : System F (P.curve j' x'))
    (hT : T.Isolates (Set.range (P.curve j' x').prestable.marks))

include hs hT in
theorem away_disk {a : Point (pullback pr p)} (hq : a ≫ σ = s x)
    {l : Fin T.size} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : w ≠ 0)
    (hp : a ≫ ρ = ((T.disk l).point w ≫ α.iso.hom) ≫
      pullback.fst pr ((P j).coordinates.point x)) :
    Away (P := P) j p a := by
  rintro ⟨t, ht⟩
  rw [hq] at ht
  apply hn
  refine hT l w hw ⟨t, ?_⟩
  apply (cancel_mono α.iso.hom).mp
  rw [α.marks]
  apply pullback.hom_ext
  · rw [← hp, ht, Category.assoc]
    change pullback.lift _ _ _ ≫ _ = s x ≫ pullback.lift _ _ _ ≫ _
    rw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hs]
  change (P.curve j x).prestable.marks t ≫ (P.curve j x).prestable.projection =
    ((T.disk l).point w ≫ α.iso.hom) ≫ (P.curve j x).prestable.projection
  rw [(P.curve j x).prestable.section_eq, Category.assoc, α.hom_over,
    (T.disk l).ground_eq hw]

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
