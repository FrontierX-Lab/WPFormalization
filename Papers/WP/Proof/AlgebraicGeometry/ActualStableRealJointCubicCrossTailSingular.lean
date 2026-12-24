import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailRank

/-! The transferred collision lies over the nonsmooth locus of the old family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "W" => Model d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₂" => source h₁
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁
local notation "U" i:max => LocalChart.domain (FramedChart.coordinates (Q₂ i))
local notation "τ" => swapFresh n
variable {i j : Index (families (stable_succ (stable_succ hr)))}

private def swap_morphism {X Y : StableMarkedCurveFamily K g (n + 2)}
    (e : relabelStableFamily X τ ⟶ Y) : X ⟶ relabelStableFamily Y τ where
  iso := e.iso
  hom_over := e.hom_over
  marks s := by
    have h := e.marks ((τ) s)
    change X.prestable.marks ((τ) ((τ) s)) ≫ e.iso.hom = Y.prestable.marks ((τ) s) at h
    rw [show (τ) ((τ) s) = s from Equiv.swap_apply_self _ _ _] at h
    exact h

set_option maxHeartbeats 1300000 in
-- Identify the old fibre and the relabelled three-point tail in the two actual charts.
theorem swapped_chart_singular {x y : W} (hx : x ∈ U i) (hy : y ∈ U j)
    (e : relabelStableFamily ((Q₂).curve i x) τ ⟶ (Q₂).curve j y) (u : Fin n)
    (hz : (F).density j u.succ y = 0) :
    ¬ Smooth ((domains h₁).curve ((F).onIndex i) ((F).onChart i x)).prestable.projection := by
  let _ := reduced_piece (Q₂) j
  have h := ((F).zero_iff h₁ j u.succ hy).mp hz
  obtain ⟨J,_⟩ := collision_split ((Q₂).family j) h₁ u.succ ((Q₂ j).coordinates.point y) h
  let _ := tail_irreducible ((Q₂ j).coordinates.point y ≫ ((Q₂).family j).ground)
  exact swapped_tail_singular (hr := hr) ((F).fixed i hx (𝟙 _)) J (swap_morphism e)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
