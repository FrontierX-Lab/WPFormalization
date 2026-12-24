import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickChoice
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferDouble
import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelJointClasses

/-! A pair on a rational tail remains on one irreducible subset after any other deletion. -/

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

def together (F : StableMarkedCurveFamily K g n) (i j : Fin n) : Prop :=
  ∃ L : Set F.prestable.curve, IsPreirreducible L ∧ F.prestable.marks i o ∈ L ∧
    F.prestable.marks j o ∈ L

theorem together_map {m : ℕ} {F : StableMarkedCurveFamily K g n}
    {G : StableMarkedCurveFamily K g m} {i j : Fin n} {u v : Fin m}
    (f : F.prestable.curve ⟶ G.prestable.curve)
    (hi : F.prestable.marks i ≫ f = G.prestable.marks u)
    (hj : F.prestable.marks j ≫ f = G.prestable.marks v)
    (h : together F i j) : together G u v := by
  obtain ⟨L,hL,ha,hb⟩ := h
  refine ⟨f '' L, hL.image f f.continuous.continuousOn, ?_, ?_⟩
  · rw [← hi]
    exact Set.mem_image_of_mem f ha
  rw [← hj]
  exact Set.mem_image_of_mem f hb

theorem terminal_fresh {F : StableMarkedCurveFamily K g n}
    {D : StableMarkedCurveFamily K 0 3} {G : StableMarkedCurveFamily K g (n + 1)}
    {t u : Fin n} (H : Split F t D G) (h : u ≠ t) : ¬ together G u.succ 0 := by
  rintro ⟨L,hL,ha,hb⟩
  have hf : G.prestable.marks 0 o ∉ Set.range H.i := by
    rw [H.fresh]
    rintro ⟨x,hx⟩
    obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback H.meet x
      (D.prestable.marks 0 o) hx
    exact Set.disjoint_left.mp (D.prestable.disjoint (show (0 : Fin 3) ≠ 2 by decide))
      (Set.mem_range_self o) ⟨z,hz⟩
  have hu : G.prestable.marks u.succ o ∉ Set.range H.j := by
    rw [H.away u h]
    rintro ⟨x,hx⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback H.meet
      (F.prestable.marks u o) x hx.symm
    exact Set.disjoint_left.mp (F.prestable.disjoint h) (Set.mem_range_self o) ⟨z,hz⟩
  obtain ⟨x,_,hi,hj⟩ := hL _ _ H.i.isClosedEmbedding.isClosed_range.isOpen_compl
    H.j.isClosedEmbedding.isClosed_range.isOpen_compl ⟨_,hb,hf⟩ ⟨_,ha,hu⟩
  exact (H.cover.symm.le (Set.mem_univ x)).elim hi hj

variable {d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {hr : 2 < 2 * g + n}

theorem collision_together {i : Index Z} {t : Fin n} {x : Model e}
    (hz : Projection.collides (stableSystem hr) Q i t x) :
    together (Q.curve i x) t.succ 0 := by
  let _ := reduced_piece Q i
  obtain ⟨H,_⟩ := collision_split (Q.family i) hr t ((Q i).coordinates.point x) hz
  let _ := tail_irreducible ((Q i).coordinates.point x ≫ (Q.family i).ground)
  exact H.end_pair

theorem collision_excludes {i : Index Z} {t u : Fin n} {x : Model e}
    (hz : Projection.collides (stableSystem hr) Q i t x) (h : u ≠ t) :
    ¬ together (Q.curve i x) u.succ 0 := by
  let _ := reduced_piece Q i
  obtain ⟨H,_⟩ := collision_split (Q.family i) hr t ((Q i).coordinates.point x) hz
  exact terminal_fresh H h

theorem together_forget (F : Projection (stableSystem hr) Q P) {i : Index Z} {t u : Fin n}
    {x : Model e} (hx : x ∈ (Q i).coordinates.domain)
    (hz : together (Q.curve i x) t.succ u.succ) :
    together (P.curve (F.onIndex i) (F.onChart i x)) t u := by
  let B := F.fixed i hx (𝟙 _)
  exact together_map B.contract (B.marks t) (B.marks u) hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
