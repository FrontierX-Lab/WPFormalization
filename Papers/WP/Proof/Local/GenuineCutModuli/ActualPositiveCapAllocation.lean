import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveSingletonIntegral
import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.Labels
import Papers.WP.Proof.Local.BorderedSource.ReferencePositivePlanarOrbitMeasure
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

/-! A labelled sphere cap with one inherited external length. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped ENNReal

namespace WP.V5.GenuineChildCut
open WP WP.External WP.External.HyperbolicPacking WP.RandomGeometry WP.V5.Stage1.SphereEdge
open WP.V5.Local.BorderedSource WP.V5.Spectral

universe u v
variable {Ψ : PsiTheory} (G : WeilPeterssonGeometry.{u, v} Ψ)

private theorem active_reindex {n m k : ℕ} (h : k ≤ m)
    (A : Fin n → ℝ) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (st : Stable 0 n) (e : Fin n ≃ Fin m) (p : Fin k → Fin n)
    (hp : ∀ i, e (p i) = Fin.castLE h i) (hA : ∀ i, A (p i) = x i)
    (hZ : ∀ j, (∀ i, j ≠ p i) → A j = 0) :
    wpVolume G 0 n A = wpVolume G 0 m (activeBoundaryLengths h x) := by
  have he : A = activeBoundaryLengths h x ∘ e := by
    funext j
    by_cases hj : ∃ i, j = p i
    · obtain ⟨i,rfl⟩ := hj
      rw [hA,comp_apply,hp,activeBoundaryLengths_apply]
    push Not at hj
    rw [hZ j hj,comp_apply,activeBoundaryLengths]
    symm
    refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    rw [←hp]
    exact e.injective.ne (Ne.symm (hj i))
  have hm : n = m := by simpa using Fintype.card_congr e
  have hx' := activeBoundaryLengths_nonneg h x hx
  have hA' : ∀ i, 0 ≤ A i := by rw [he]; exact fun i => hx' _
  have stm : Stable 0 m := hm ▸ st
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel Ψ G _ _ _ st hA',
    WP.Geometry.wpVolume_eq_boundaryVolumeModel Ψ G _ _ _ stm hx',he]
  exact boundaryVolumeModel_reindex Ψ _ _ _ _ e

variable {k : ℕ} (I : Finset (Fin (k + 1))) (hI : Fin.last k ∉ I)
  (L t : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t)
local notation "D" => capCut I
local notation "A" c:max => inheritedCutLengths (D) c (carrierBoundaryLengths k
  (fun _ : Fin 1 => L)) (fun _ => t)
local notation "idx" c:max => Fintype.equivFin ((D).Boundary c)
local notation "edge" c:max => (idx c) (.inr ⟨(0,c),rfl⟩)

private theorem outer_zero (i : Fin (k + 1)) (hi : i ≠ Fin.last k) :
    carrierBoundaryLengths k (fun _ : Fin 1 => L) i = 0 := by
  revert hi
  refine Fin.addCases ?_ ?_ i
  · intro j _
    exact Fin.append_left _ _ _
  · intro j hj
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact (hj (by apply Fin.ext; simp)).elim

private theorem edge_eval (c : Fin 2) : (A c) (edge c) = t := by
  unfold inheritedCutLengths
  simp only [Equiv.symm_apply_apply]
  rfl

include hI ht in
theorem positive_cap_zero_allocation {l : ℕ} (hc : (D).boundaryCount 0 = l + 1)
    (hs : Stable 0 ((D).boundaryCount 0)) :
    wpVolume G 0 ((D).boundaryCount 0) (A 0) =
      wpVolume G 0 (l + 1) (activeBoundaryLengths (show 1 ≤ l + 1 by omega)
        (fun _ : Fin 1 => t)) := by
  classical
  let u : Fin ((D).boundaryCount 0) := edge 0
  let g := finCongr hc
  let e := g.trans (Equiv.swap (g u) 0)
  refine active_reindex G _ _ _ (fun _ => ht) hs e (fun _ => u) ?_
    (fun _ => edge_eval I L t 0) ?_
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [e]
  intro i hi
  obtain ⟨z,rfl⟩ := (idx 0).surjective i
  unfold inheritedCutLengths
  rw [Equiv.symm_apply_apply]
  rcases z with ⟨j,hj⟩ | ⟨⟨j,c⟩,hj⟩
  · apply outer_zero
    intro he
    change j = Fin.last k at he
    subst j
    simp [capCut,hI] at hj
  · change c = 0 at hj
    subst c
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    exact (hi 0 rfl).elim

include hI hL ht in
theorem positive_cap_one_allocation {a : ℕ} (hc : (D).boundaryCount 1 = a + 2)
    (hs : Stable 0 ((D).boundaryCount 1)) :
    wpVolume G 0 ((D).boundaryCount 1) (A 1) =
      wpVolume G 0 (a + 2) (activeBoundaryLengths (show 2 ≤ a + 2 by omega) ![L,t]) := by
  classical
  let v : Fin ((D).boundaryCount 1) := edge 1
  let u : Fin ((D).boundaryCount 1) := (idx 1) (.inl ⟨Fin.last k,by simp [capCut,hI]⟩)
  have hne : v ≠ u := fun h => by
    have h' := (idx 1).injective h
    cases h'
  let g := (finCongr hc).trans (Equiv.swap ((finCongr hc) u) 0)
  have gu : g u = 0 := by simp [g]
  have gv : g v ≠ 0 := gu ▸ g.injective.ne hne
  let e := g.trans (Equiv.swap (g v) 1)
  have eu : e u = 0 := by
    rw [Equiv.trans_apply,gu,Equiv.swap_apply_of_ne_of_ne gv.symm
      (by intro h; have h' := congrArg Fin.val h; simp at h')]
  have ev : e v = 1 := by simp [e]
  have hu : (A 1) u = L := by
    unfold inheritedCutLengths u
    rw [Equiv.symm_apply_apply]
    change carrierBoundaryLengths k (fun _ : Fin 1 => L) (Fin.last k) = L
    have he : Fin.last k = Fin.natAdd k (0 : Fin 1) := by apply Fin.ext; simp
    rw [he,carrierBoundaryLengths,Fin.append_right]
  refine active_reindex G _ _ _ ?_ hs e ![u,v] ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hL
    · exact ht
  · intro i
    fin_cases i
    · exact eu
    · exact ev
  · intro i
    fin_cases i
    · exact hu
    · exact edge_eval I L t 1
  intro i hi
  obtain ⟨z,rfl⟩ := (idx 1).surjective i
  unfold inheritedCutLengths
  rw [Equiv.symm_apply_apply]
  rcases z with ⟨j,hj⟩ | ⟨⟨j,c⟩,hj⟩
  · apply outer_zero
    intro he
    change j = Fin.last k at he
    subst j
    exact (hi 0 rfl).elim
  · change c = 1 at hj
    subst c
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    exact (hi 1 rfl).elim

end WP.V5.GenuineChildCut
