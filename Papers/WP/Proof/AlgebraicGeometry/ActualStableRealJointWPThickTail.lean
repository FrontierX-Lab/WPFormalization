import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickGlobal

/-! An irreducible three-marked tail cannot meet a different such tail in a section. -/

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



namespace Tail

local notation "o" => IsLocalRing.closedPoint ℂ

variable {F : StableMarkedCurveFamily k g n} {D : StableMarkedCurveFamily k 0 3}
    {G : StableMarkedCurveFamily k g (n + 1)} {t : Fin n}
    (H : Split F t D G)


include H

theorem Split.terminal (L : Set G.prestable.curve) (hL : IsPreirreducible L)
    (ha : G.prestable.marks t.succ o ∈ L)
    (s : Fin (n + 1)) (hs : G.prestable.marks s o ∈ L) :
    s = 0 ∨ s = t.succ := by
  by_contra! he
  obtain h|⟨u,hu⟩ := Fin.eq_zero_or_eq_succ s
  · exact he.1 h
  subst s
  have hne : u ≠ t := fun h => he.2 (congrArg Fin.succ h)
  have h₁ : G.prestable.marks t.succ o ∉ Set.range H.i := by
    rw [H.here]
    rintro ⟨x,hx⟩
    obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback H.meet x
      (D.prestable.marks 1 o) hx
    exact Set.disjoint_left.mp (D.prestable.disjoint (show (1 : Fin 3) ≠ 2 by decide))
      (Set.mem_range_self o) ⟨z,hz⟩
  have h₂ : G.prestable.marks u.succ o ∉ Set.range H.j := by
    rw [H.away u hne]
    rintro ⟨x,hx⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback H.meet
      (F.prestable.marks u o) x hx.symm
    exact Set.disjoint_left.mp (F.prestable.disjoint hne) (Set.mem_range_self o) ⟨z,hz⟩
  obtain ⟨x,_,hi,hj⟩ := hL _ _ H.i.isClosedEmbedding.isClosed_range.isOpen_compl
    H.j.isClosedEmbedding.isClosed_range.isOpen_compl ⟨_,ha,h₁⟩ ⟨_,hs,h₂⟩
  exact (H.cover.symm.le (Set.mem_univ x)).elim hi hj

theorem Split.end_pair [IrreducibleSpace D.prestable.curve] :
    ∃ L : Set G.prestable.curve, IsPreirreducible L ∧ G.prestable.marks t.succ o ∈ L ∧
      G.prestable.marks 0 o ∈ L := by
  refine ⟨Set.range H.j,?_,?_,?_⟩
  · rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image H.j H.j.continuous.continuousOn
  · rw [H.here]
    exact Set.mem_range_self _
  rw [H.fresh]
  exact Set.mem_range_self _

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
