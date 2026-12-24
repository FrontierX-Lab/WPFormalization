import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneBasisLifting

/-! Adapted bases from an exact comparison in a common generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

namespace Valuation

variable {R A B C W : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [AddCommGroup W] [Module R W]
    (U : Submodule R A) (V : Submodule R B) (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B))
    (hf : ∀ a b, a ∈ U → b ∈ U → f a = f b → a = b)
    (hg : ∀ a b, a ∈ V → b ∈ V → g a = g b → a = b)
    (l : B →ₗ[R] W) {r d : ℕ} (x : Fin r → A) (y : Fin r → B)
    (hy : ∀ j, y j ∈ V) (eq : ∀ j, g (y j) = f (x j))

include h eq in
private theorem sum_square (c : Fin r → R) :
    g (∑ j, c j • y j) = f (∑ j, c j • x j) := by
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,eq]
  exact congrArg (· * f (x j)) (RingHom.congr_fun h (c j)).symm

include h hf hg in
theorem lift_of_exact
    (he : ∀ b ∈ V, l b = 0 ↔ ∃ a ∈ U, g b = f a)
    (hu : ∀ a ∈ U, ∃ b ∈ V, g b = f a)
    (hl : CoversJets V l)
    (hx : LinearIndependent R x) (hs : Submodule.span R (Set.range x) = U)
    (z : Module.Basis (Fin d) R W) :
    ∃ w : Fin (r + d) → B, LinearIndependent R w ∧ Submodule.span R (Set.range w) = V ∧
      (∀ j, g (w (Fin.castAdd d j)) = f (x j)) ∧
      (∀ j : Fin d, l (w (Fin.natAdd r j)) = z j) := by
  have hm (j : Fin r) : x j ∈ U := hs ▸ Submodule.subset_span (Set.mem_range_self _)
  choose y hy hey using fun j => hu _ (hm j)
  let P := Submodule.span R (Set.range y)
  let i := AlgHom.id R B
  have hv : P ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hy)
  have hk : P ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (he _ (hy j)).mpr ⟨_,hm j,hey j⟩
  have hi : LinearIndependent R y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hx c
    apply hf _ _ (U.sum_mem fun j _ => U.smul_mem _ (hm j)) U.zero_mem
    rw [← sum_square f g h x y hey c,hc,map_zero,map_zero]
  have hp : Recovers P V i l := by
    intro b hb hzero
    obtain ⟨a,ha,ha'⟩ := (he b hb).mp hzero
    rw [← hs] at ha
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := x)).mp ha
    have ht : ∑ j, c j • y j ∈ P :=
      P.sum_mem fun j _ => P.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    exact ⟨_,ht,hg _ _ (hv ht) hb ((sum_square f g h x y hey c).trans ha'.symm)⟩
  obtain ⟨w,hw,hw',ha,hz⟩ := Jets.lift_family P V i l y z
    (fun _ _ e => e) (fun _ e => hv e) (fun _ e => hk e) hp hl hi rfl
    z.linearIndependent z.span_eq
  exact ⟨w,hw,hw',fun j => (congrArg g (ha j)).trans (hey j),hz⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
