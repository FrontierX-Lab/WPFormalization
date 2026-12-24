import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.JordanCrossingParity
import Mathlib.Algebra.Order.ToIntervalMod

/-! The two native crossing points divide the periodic replacement into
two arcs on opposite closed sides of the same original seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function _root_.Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable {X : Type} [TopologicalSpace X]

omit [TopologicalSpace X] in
private theorem range_periodic_eq_image_Ico (a : ℝ → X) {P : ℝ} (hP : 0 < P)
    (hPer : Periodic a P) (s : ℝ) : range a = a '' Ico s (s+P) := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    let z := toIcoMod hP s t
    obtain ⟨hz,m,hm⟩ := (toIcoMod_eq_iff hP).mp (show z = toIcoMod hP s t from rfl)
    refine ⟨z,hz,?_⟩
    calc
      a z = a (z+m • P) := (hPer.zsmul m z).symm
      _ = a t := congrArg a hm.symm
  · exact image_subset_range _ _

/-- When a simple periodic curve has exactly its two transverse marked
points on a seam, the two intervening arcs belong to opposite closed
sides. The endpoint arcs are included as limits of the same interiors. -/
theorem replacement_two_arcs_lie_on_opposite_closed_sides
    (a : ℝ → X) (ha : Continuous a) {P s t : ℝ}
    (hP : 0 < P) (hPer : Periodic a P)
    (hst : s < t) (htP : t < s+P) (hInj : InjOn a (Ico s (s+P)))
    (C U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hDisj : Disjoint U V)
    (hSides : Cᶜ = U ∪ V) (hUp : a s ∈ closure U) (hVp : a s ∈ closure V)
    (hCross : CrossAt C (range a) (a s))
    (hTwo : range a ∩ C = {a s,a t}) :
    (a '' Icc s t ⊆ closure U ∧ a '' Icc t (s+P) ⊆ closure V) ∨
    (a '' Icc s t ⊆ closure V ∧ a '' Icc t (s+P) ⊆ closure U) := by
  let A := a '' Ioo s t
  let B := a '' Ioo t (s+P)
  have hsI : s ∈ Ico s (s+P) := ⟨le_rfl,by linarith⟩
  have htI : t ∈ Ico s (s+P) := ⟨hst.le,htP⟩
  have hBoth (v : ℝ) (hv : v ∈ Ico s (s+P)) (hs : v ≠ s) (ht : v ≠ t) : a v ∈ U ∪ V := by
    rw [←hSides]
    intro hC
    have hHit : a v ∈ range a ∩ C := ⟨mem_range_self v,hC⟩
    rw [hTwo] at hHit
    rcases hHit with hm | hm
    · exact hs (hInj hv hsI (mem_singleton_iff.mp hm))
    · exact ht (hInj hv htI (mem_singleton_iff.mp hm))
  have hA : A ⊆ U ∪ V := by
    rintro _ ⟨v,hv,rfl⟩
    exact hBoth v ⟨hv.1.le,hv.2.trans htP⟩ hv.1.ne' hv.2.ne
  have hB : B ⊆ U ∪ V := by
    rintro _ ⟨v,hv,rfl⟩
    exact hBoth v ⟨(hst.trans hv.1).le,hv.2⟩ (hst.trans hv.1).ne' hv.1.ne'
  have hAconn : IsPreconnected A := isPreconnected_Ioo.image _ ha.continuousOn
  have hBconn : IsPreconnected B := isPreconnected_Ioo.image _ ha.continuousOn
  have hDecomp : range a ⊆ A ∪ B ∪ C := by
    intro y hy
    rw [range_periodic_eq_image_Ico a hP hPer s] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    rcases lt_or_eq_of_le hv.1 with h | rfl
    · rcases lt_trichotomy v t with hv' | he | hv'
      · exact Or.inl (Or.inl ⟨v,⟨h,hv'⟩,rfl⟩)
      · right
        have hc : a v ∈ range a ∩ C := hTwo.symm ▸ Or.inr (congrArg a he)
        exact hc.2
      · exact Or.inl (Or.inr ⟨v,⟨hv',hv.2⟩,rfl⟩)
    · right
      have hc : a s ∈ range a ∩ C := hTwo.symm ▸ Or.inl rfl
      exact hc.2
  have hMeets := crossAt_meets_both_sides hCross hU hV hDisj hSides hUp hVp
  have hNotOne {R S : Set X} (hRS : Disjoint R S) (hSC : S ⊆ Cᶜ)
      (hRA : A ⊆ R) (hRB : B ⊆ R) (hMeet : (S ∩ (range a \ {a s})).Nonempty) : False := by
    obtain ⟨x,hSx,hDx,_⟩ := hMeet
    rcases hDecomp hDx with h | h
    · rcases h with h | h
      · exact (Set.disjoint_left.mp hRS) (hRA h) hSx
      · exact (Set.disjoint_left.mp hRS) (hRB h) hSx
    · exact (hSC hSx) h
  have hUC : U ⊆ Cᶜ := by rw [hSides]; exact subset_union_left
  have hVC : V ⊆ Cᶜ := by rw [hSides]; exact subset_union_right
  have hFinish {R : Set X} {x y : ℝ} (hxy : x < y) (hSub : a '' Ioo x y ⊆ R) :
      a '' Icc x y ⊆ closure R := by
    rw [← closure_Ioo hxy.ne]
    exact (image_closure_subset_closure_image ha).trans (closure_mono hSub)
  rcases hAconn.subset_or_subset hU hV hDisj hA with hAu | hAv <;>
    rcases hBconn.subset_or_subset hU hV hDisj hB with hBu | hBv
  · exact (hNotOne hDisj hVC hAu hBu hMeets.2).elim
  · exact Or.inl ⟨hFinish hst hAu,hFinish htP hBv⟩
  · exact Or.inr ⟨hFinish hst hAv,hFinish htP hBu⟩
  · exact (hNotOne hDisj.symm hUC hAv hBv hMeets.1).elim

#print axioms replacement_two_arcs_lie_on_opposite_closed_sides

end WP.V5.BoundaryRelabelProposal
