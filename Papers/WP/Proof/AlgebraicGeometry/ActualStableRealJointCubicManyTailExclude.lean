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

variable {hr : 2 < 2 * g + n} {F G : StableMarkedCurveFamily K g n}
    {X Y : StableMarkedCurveFamily K g (n + 1)}
    {A D : StableMarkedCurveFamily K 0 3} {t u : Fin n}
    {σ : Equiv.Perm (Fin (n + 1))}

private theorem three_marks {v w : Fin n}
    (h : ∀ r : Fin n, r = t ∨ r = v ∨ r = w) : n ≤ 3 := by
  have he : Finset.univ ⊆ ({t,v,w} : Finset (Fin n)) := by
    intro r _
    simpa using h r
  have hc := Finset.card_le_card he
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact hc.trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (by rw [Finset.card_singleton]))))

set_option maxHeartbeats 1400000 in
-- The component carrying both terminal marks would have genus zero and at most three old marks.
theorem many_split_impossible (h : 2 < 2 * g + (n - 1))
    [IrreducibleSpace F.prestable.curve] [IrreducibleSpace D.prestable.curve]
    (I : Split F t A X) (J : Split G u D Y)
    (e : relabelStableFamily X σ ⟶ Y) (h₀ : σ 0 ≠ 0) (h₁ : σ u.succ ≠ 0) : False := by
  obtain ⟨v,hv⟩ := Fin.exists_succ_eq_of_ne_zero h₀
  obtain ⟨w,hw⟩ := Fin.exists_succ_eq_of_ne_zero h₁
  have hmark (r : Fin (n + 1)) : X.prestable.marks (σ r) ≫ e.iso.hom =
      Y.prestable.marks r := e.marks r
  have him : Set.range (I.i ≫ e.iso.hom) = Set.range J.j := by
    by_cases ht : v = t
    · have hw' : w ≠ t := by
        intro h'
        apply Fin.succ_ne_zero u
        exact σ.injective (hw.symm.trans ((congrArg Fin.succ (h'.trans ht.symm)).trans hv))
      exact component_image I J e.iso hw' (Or.inr rfl) (by rw [hw]; exact hmark _)
    exact component_image I J e.iso ht (Or.inl rfl) (by rw [hv]; exact hmark _)
  have hover : e.iso.hom ≫ Y.prestable.projection = X.prestable.projection := e.hom_over
  have hgen := component_genus F D Y.prestable.projection _ _
    (show (I.i ≫ e.iso.hom) ≫ Y.prestable.projection = F.prestable.projection by
      rw [Category.assoc,hover,I.hi]) J.hj him
  have hn : n ≤ 3 := by
    apply three_marks (t := t) (v := v) (w := w)
    intro r
    by_cases hr' : r = t
    · exact Or.inl hr'
    right
    have hv' : σ.symm r.succ ≠ 0 ∨ r = v := by
      apply or_iff_not_imp_left.mpr
      intro hh
      apply Fin.succ_injective
      rw [hv,← not_not.mp hh,Equiv.apply_symm_apply]
    rcases hv' with hv' | hv'
    · obtain ⟨z,hz⟩ := Fin.exists_succ_eq_of_ne_zero hv'
      have hs : σ z.succ = r.succ := by rw [hz,Equiv.apply_symm_apply]
      by_cases hzu : z = u
      · right
        apply Fin.succ_injective
        rw [hw,← hs,hzu]
      exfalso
      apply retained_off J hzu
      rw [← hmark,hs,← him,I.away _ hr',Category.assoc]
      exact Set.mem_range_self _
    exact Or.inl hv'
  omega

theorem many_tail_singular (hs₀ : 2 < 2 * g + (n - 1)) (B : Fibre.Lift hr F)
    [IrreducibleSpace D.prestable.curve] (J : Split G u D Y)
    (e : relabelStableFamily B.source σ ⟶ Y) (h₀ : σ 0 ≠ 0) (h₁ : σ u.succ ≠ 0) :
    ¬ Smooth F.prestable.projection := by
  intro hs
  let _ := Fibre.Moving.integral F
  by_cases h : ∃ v, B.point = F.prestable.marks v
  · obtain ⟨v,hv⟩ := h
    obtain ⟨I,_⟩ := B.collision v hv
    exact many_split_impossible hs₀ I J e h₀ h₁
  push Not at h
  let _ := Drop.old_smooth hr B h
  let _ := Fibre.Moving.integral B.source
  have h₂ : σ.symm 0 ≠ 0 := fun h => h₀ ((congrArg σ h.symm).trans (σ.apply_symm_apply 0))
  obtain ⟨v,hv⟩ := Fin.exists_succ_eq_of_ne_zero h₂
  have hv' : v ≠ u := by
    intro h'
    apply h₁
    rw [← h',hv,Equiv.apply_symm_apply]
  have he : together B.source (σ v.succ) (σ 0) :=
    ⟨Set.univ,PreirreducibleSpace.isPreirreducible_univ,Set.mem_univ _,Set.mem_univ _⟩
  exact terminal_fresh J hv' (together_map e.iso.hom (e.marks _) (e.marks _) he)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
