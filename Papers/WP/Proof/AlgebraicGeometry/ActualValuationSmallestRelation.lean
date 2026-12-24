import Papers.WP.Proof.AlgebraicGeometry.ActualValuationMinimalPresentation

/-! A strictly shorter torsion relation modulo the residue field forces freeness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing


variable {V M : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M]

theorem factor_maximal {x : M} (h : x ∈ maximalIdeal V • (⊤ : Submodule V M)) :
    ∃ a ∈ maximalIdeal V, ∃ y : M, x = a • y := by
  refine Submodule.smul_induction_on h (fun a ha y _ => ⟨a,ha,y,rfl⟩) ?_
  rintro _ _ ⟨a,ha,u,rfl⟩ ⟨b,hb,v,rfl⟩
  rcases ValuationRing.dvd_total a b with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨a,ha,u + t • v,by rw [smul_add,mul_smul]⟩
  exact ⟨b,hb,t • u + v,by rw [smul_add,mul_smul]⟩

private theorem finite_min (s : Finset V) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, a ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b,hb,h⟩ := ih ht
      rcases ValuationRing.dvd_total a b with e|e
      · refine ⟨a,Finset.mem_insert_self _ _,fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact dvd_refl _
        exact e.trans (h x hx)
      refine ⟨b,Finset.mem_insert_of_mem hb,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact e
      exact h x hx
    rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    exact ⟨a,by simp,by simp⟩

theorem smallest {n : ℕ} (N : Submodule V (Fin n → V)) (hN : N.FG) (hn : N ≠ ⊥) :
    ∃ (x : Fin n → V) (i : Fin n), x ∈ N ∧ x i ≠ 0 ∧ ∀ y ∈ N, ∀ j, x i ∣ y j := by
  classical
  obtain ⟨s,hs⟩ := hN
  let T := s ×ˢ (Finset.univ : Finset (Fin n))
  let B := T.image (fun z => z.1 z.2)
  have hn' : ∃ b ∈ B, b ≠ 0 := by
    by_contra! h
    apply hn
    rw [← hs,eq_bot_iff]
    apply Submodule.span_le.mpr
    intro x hx
    change x = 0
    ext j
    exact h _ (Finset.mem_image.mpr ⟨(x,j),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,rfl⟩)
  obtain ⟨b,hb,hb'⟩ := hn'
  obtain ⟨a,ha,hd⟩ := finite_min B ⟨b,hb⟩
  have he : a ≠ 0 := by
    intro h
    exact hb' (zero_dvd_iff.mp (h ▸ hd b hb))
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.mp ha
  rw [← hs]
  refine ⟨x,i,Submodule.subset_span (Finset.mem_product.mp hx).1,he,?_⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    exact fun j => hd _ (Finset.mem_image.mpr
      ⟨(z,j),Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩,rfl⟩)
  | zero => exact fun _ => dvd_zero _
  | add _ _ _ _ h₁ h₂ => exact fun j => dvd_add (h₁ j) (h₂ j)
  | smul r _ _ h => exact fun j => dvd_mul_of_dvd_right (h j) r

end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
