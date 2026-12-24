import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMotion

/-! Match finite marked families while preserving the analytic germ at every label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open Function WP.Topology.SurfaceMarkedPointMotion
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ) ∞ M]

variable [PreconnectedSpace M] {n : ℕ}

theorem disjoint_match (a b : Fin n → M) (ha : Injective a) (hb : Injective b)
    (hne : ∀ i j, a i ≠ b j) :
    ∃ f : M ≃ₜ M, ∀ i, Regular f (a i) ∧ f (a i) = b i := by
  classical
  have hs (I : Finset (Fin n)) : ∃ f : M ≃ₜ M, ∀ i, Regular f (a i) ∧
      f (a i) = if i ∈ I then b i else a i := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl M, fun i =>
        ⟨regular_fixed (Eventually.of_forall fun _ => rfl), by simp⟩⟩
    | @insert i I hi ih =>
      obtain ⟨f, hf⟩ := ih
      let S := a '' {i}ᶜ ∪ b '' {i}ᶜ
      have hS : S.Finite := ((toFinite _).image a).union ((toFinite _).image b)
      let U := univ \ S
      have h₁ : a i ∈ U := by
        refine ⟨trivial, ?_⟩
        rintro (⟨j, hj, he⟩ | ⟨j, _, he⟩)
        · exact hj (ha he)
        · exact hne _ _ he.symm
      have h₂ : b i ∈ U := by
        refine ⟨trivial, ?_⟩
        rintro (⟨j, _, he⟩ | ⟨j, hj, he⟩)
        · exact hne _ _ he
        · exact hj (hb he)
      obtain ⟨g, hg, hr, he⟩ := move U (isOpen_univ.sdiff hS.isClosed)
        (preconnected_open_diff_finite univ isOpen_univ isPreconnected_univ S hS) h₁ h₂
      refine ⟨f.trans g, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        have hx : f (a i) = a i := by rw [(hf i).2, ite_eq_right hi]
        exact ⟨(hf i).1.trans (hx.symm ▸ hr), by
          rw [Homeomorph.trans_apply, hx, he, ite_eq_left (Finset.mem_insert_self _ _)]⟩
      have hm : f (a j) ∉ U := by
        rw [(hf j).2]
        intro h
        split at h
        · exact h.2 (Or.inr ⟨j, hj, rfl⟩)
        · exact h.2 (Or.inl ⟨j, hj, rfl⟩)
      have ht := hg.fix hm
      refine ⟨(hf j).1.trans (regular_fixed ht), ?_⟩
      rw [Homeomorph.trans_apply, ht.self_of_nhds, (hf j).2]
      simp [hj]
  obtain ⟨f, hf⟩ := hs Finset.univ
  exact ⟨f, fun i => ⟨(hf i).1, by simpa using (hf i).2⟩⟩

theorem match_germs [Infinite M] (a b : Fin n → M) (ha : Injective a) (hb : Injective b) :
    ∃ f : M ≃ₜ M, ∀ i, Regular f (a i) ∧ f (a i) = b i := by
  let U := (range a ∪ range b)ᶜ
  have hU : U.Infinite := ((finite_range a).union (finite_range b)).infinite_compl
  let _ : Infinite U := hU.to_subtype
  let t := Infinite.natEmbedding U
  let c (i : Fin n) : M := (t i.val).val
  have hc : Injective c := fun _ _ h => Fin.ext (t.injective (Subtype.ext h))
  obtain ⟨g, hg⟩ := disjoint_match a c ha hc
    (fun i j h => (t j.val).property (Or.inl ⟨i, h⟩))
  obtain ⟨f, hf⟩ := disjoint_match c b hc hb
    (fun i j h => (t i.val).property (Or.inr ⟨j, h.symm⟩))
  exact ⟨g.trans f, fun i => ⟨(hg i).1.trans (by rw [(hg i).2]; exact (hf i).1),
    (congrArg f (hg i).2).trans (hf i).2⟩⟩

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
