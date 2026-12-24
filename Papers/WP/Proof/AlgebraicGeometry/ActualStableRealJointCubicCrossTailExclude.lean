import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailImage

/-! A tail avoiding the forgotten mark rules out a smooth stabilized curve. -/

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

open Collision (stable_succ)

private theorem swap_regular (u : Fin n) :
    swapFresh n u.succ.succ = u.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))

private theorem few_marks {t : Fin (n + 1)} {u : Fin n}
    (h : ∀ v : Fin n, v.succ ≠ t → v = u) : n ≤ 2 := by
  by_contra! hf
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have hh (w : Fin n) : w.succ = t ∨ w = u := or_iff_not_imp_left.mpr (h w)
  have ha := hh a
  have hb := hh b
  have hc := hh c
  simp only [a,b,c,Fin.ext_iff,Fin.val_succ] at ha hb hc
  omega

variable {hr : 2 < 2 * g + n} {F G : StableMarkedCurveFamily K g (n + 1)}
    {X Y : StableMarkedCurveFamily K g (n + 2)}
    {A D : StableMarkedCurveFamily K 0 3} {t : Fin (n + 1)} {u : Fin n}

set_option maxHeartbeats 1100000 in
-- Use both exchanged markings to identify the component and compare its arithmetic genus.
theorem swapped_split_impossible (h : 2 < 2 * g + n)
    [IrreducibleSpace F.prestable.curve] [IrreducibleSpace D.prestable.curve]
    (I : Split F t A X) (J : Split G u.succ D Y)
    (e : X ⟶ relabelStableFamily Y (swapFresh n)) : False := by
  have hmark (w : Fin n) : X.prestable.marks w.succ.succ ≫ e.iso.hom =
      Y.prestable.marks w.succ.succ :=
    (e.marks _).trans (congrArg Y.prestable.marks (swap_regular w))
  have him : Set.range (I.i ≫ e.iso.hom) = Set.range J.j := by
    by_cases ht : 0 = t
    · exact component_image I J e.iso (v := u.succ) (by rw [← ht]; exact Fin.succ_ne_zero _)
        (Or.inr rfl) (hmark u)
    exact component_image I J e.iso ht (Or.inl rfl)
      ((e.marks _).trans (congrArg Y.prestable.marks (Equiv.swap_apply_right _ _)))
  have hover : e.iso.hom ≫ Y.prestable.projection = X.prestable.projection := e.hom_over
  have hgen := component_genus F D Y.prestable.projection _ _
    (show (I.i ≫ e.iso.hom) ≫ Y.prestable.projection = F.prestable.projection by
      rw [Category.assoc,hover,I.hi]) J.hj him
  have hn : n ≤ 2 := by
    apply few_marks (t := t) (u := u)
    intro v hv
    by_contra hne
    have hnot := retained_off J (v := v.succ) (fun he => hne (Fin.succ_injective _ he))
    apply hnot
    rw [← hmark,← him,I.away _ hv,Category.assoc]
    exact Set.mem_range_self _
  omega

theorem swapped_tail_singular (B : Fibre.Lift (stable_succ hr) F)
    [IrreducibleSpace D.prestable.curve] (J : Split G u.succ D Y)
    (e : B.source ⟶ relabelStableFamily Y (swapFresh n)) :
    ¬ Smooth F.prestable.projection := by
  intro hs
  let _ := Fibre.Moving.integral F
  by_cases h : ∃ v, B.point = F.prestable.marks v
  · obtain ⟨v,hv⟩ := h
    obtain ⟨I,_⟩ := B.collision v hv
    exact swapped_split_impossible hr I J e
  push Not at h
  let _ := Drop.old_smooth (stable_succ hr) B h
  let _ := Fibre.Moving.integral B.source
  have he : together B.source 0 (Fin.succ 0) :=
    ⟨Set.univ,PreirreducibleSpace.isPreirreducible_univ,Set.mem_univ _,Set.mem_univ _⟩
  exact terminal_fresh J (Fin.succ_ne_zero u).symm (together_map e.iso.hom
    ((e.marks _).trans (congrArg Y.prestable.marks (Equiv.swap_apply_left _ _)))
    ((e.marks _).trans (congrArg Y.prestable.marks (Equiv.swap_apply_right _ _))) he)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
