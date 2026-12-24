import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransition

/-! Gluing the analytic change of parameter along the open matching locus. -/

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

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D E : Disk p)

def overlap : Set ℂ := {z | z ∈ ball (0 : ℂ) D.r ∧
  ∃ t ∈ ball (0 : ℂ) E.r, D.point z = E.point t}

open Classical in
def transfer (z : ℂ) : ℂ := if h : z ∈ D.overlap E then h.2.choose else 0

theorem moves {x : ℂ} (h : x ∈ D.overlap E) :
    D.transfer E x ∈ ball (0 : ℂ) E.r ∧ D.point x = E.point (D.transfer E x) := by
  simp only [transfer,dite_eq_left h]
  exact h.2.choose_spec

theorem transfer_eq {x y : ℂ} (hx : x ∈ ball (0 : ℂ) D.r) (hy : y ∈ ball (0 : ℂ) E.r)
    (he : D.point x = E.point y) : D.transfer E x = y := by
  obtain ⟨ht,ht'⟩ := D.moves E ⟨hx,y,hy,he⟩
  exact E.inj (ball_subset_closedBall ht) (ball_subset_closedBall hy) (ht'.symm.trans he)

theorem overlap_open : IsOpen (D.overlap E) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx,y,hy,he⟩
  obtain ⟨f,_,_,h⟩ := D.transition E hx hy he
  filter_upwards [isOpen_ball.eventually_mem hx,h] with z hz hz'
  exact ⟨hz,f z,hz'⟩

theorem transfer_analytic {x : ℂ} (h : x ∈ D.overlap E) :
    AnalyticAt ℂ (D.transfer E) x := by
  obtain ⟨hx,y,hy,he⟩ := h
  obtain ⟨f,hf,_,h⟩ := D.transition E hx hy he
  apply hf.congr
  filter_upwards [isOpen_ball.eventually_mem hx,h] with z hz hz'
  exact (D.transfer_eq E hz hz'.1 hz'.2).symm

theorem reverse {x : ℂ} (h : x ∈ D.overlap E) :
    D.transfer E x ∈ E.overlap D ∧ E.transfer D (D.transfer E x) = x := by
  obtain ⟨ht,ht'⟩ := D.moves E h
  exact ⟨⟨ht,x,h.1,ht'.symm⟩,E.transfer_eq D ht h.1 ht'.symm⟩

def change : OpenPartialHomeomorph ℂ ℂ where
  toFun := D.transfer E
  invFun := E.transfer D
  source := D.overlap E
  target := E.overlap D
  map_source' _ h := (D.reverse E h).1
  map_target' _ h := (E.reverse D h).1
  left_inv' _ h := (D.reverse E h).2
  right_inv' _ h := (E.reverse D h).2
  open_source := D.overlap_open E
  open_target := E.overlap_open D
  continuousOn_toFun _ h := (D.transfer_analytic E h).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (E.transfer_analytic D h).continuousAt.continuousWithinAt

end Disk


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
