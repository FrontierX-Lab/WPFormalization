import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFlatOpen

/-! Flatness of the closed union over a local base, using affine rectangles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z} {r : Z ⟶ S}

private theorem off_branch [IsAffine S] [IsClosedImmersion i] [IsClosedImmersion j]
    [Flat (i ≫ r)] (h : i.ker ⊓ j.ker = ⊥)
    {z : Z} (hz : z ∉ Set.range j) :
    ∃ U : Z.affineOpens, z ∈ U.1 ∧ (r.appLE ⊤ U (by simp)).hom.Flat := by
  obtain ⟨_, ⟨W,hW,rfl⟩,hzW,hc⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show z ∈ (Set.range j)ᶜ from hz)
      j.isClosedEmbedding.isClosed_range.isOpen_compl
  refine ⟨⟨W,hW⟩,hzW,single_app h _ ?_⟩
  apply bot_unique
  exact fun x hx => (hc hx (Set.mem_range_self x)).elim

namespace Gluing

variable {R : Type} [CommRing R] [IsLocalRing R]
    {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
    {a : Spec (CommRingCat.of R) ⟶ X} {b : Spec (CommRingCat.of R) ⟶ Y}
    {r : Z ⟶ Spec (CommRingCat.of R)} (D : Gluing p q a b r i j)

include D in
theorem local_flat [Flat p] [Flat q] : Flat r := by
  let _ := D.first
  let _ := D.second
  let _ : Flat (i ≫ r) := D.over_i.symm ▸ (inferInstance : Flat p)
  let _ : Flat (j ≫ r) := D.over_j.symm ▸ (inferInstance : Flat q)
  have H (z : Z) : ∃ U : Z.affineOpens, z ∈ U.1 ∧ (r.appLE ⊤ U (by simp)).hom.Flat := by
    by_cases hx : z ∈ Set.range i
    · by_cases hy : z ∈ Set.range j
      · obtain ⟨U,hU,u,hu,a',ea⟩ := neighbourhood a
        obtain ⟨V,hV,v,hv,b',eb⟩ := neighbourhood b
        obtain ⟨w,hw,_,_,hr⟩ := open_rectangle D.square u v
        let W := D.inc ⁻¹ᵁ w.opensRange
        let f := D.inc ≫ D.left
        let g := D.inc ≫ D.right
        have hm (z : Z) : z ∈ W ↔ f z ∈ Set.range u ∧ g z ∈ Set.range v := by
          change D.inc z ∈ Set.range w ↔ _
          rw [hr]
          rfl
        have hl : i ≫ f = 𝟙 _ := by unfold f; rw [← Category.assoc,D.ll]
        have hl' : i ≫ g = p ≫ b := by unfold g; rw [← Category.assoc,D.lr]
        have ht : j ≫ g = 𝟙 _ := by unfold g; rw [← Category.assoc,D.rr]
        have ht' : j ≫ f = q ≫ a := by unfold f; rw [← Category.assoc,D.rl]
        have hs (x : X) : g (i x) ∈ Set.range v :=
          ⟨b' (p x), by
            rw [← Scheme.Hom.comp_apply i g, hl', ← Scheme.Hom.comp_apply b' v, eb]; rfl⟩
        have ht'' (y : Y) : f (j y) ∈ Set.range u :=
          ⟨a' (q y), by
            rw [← Scheme.Hom.comp_apply j f, ht', ← Scheme.Hom.comp_apply a' u, ea]; rfl⟩
        have hwz : z ∈ W := by
          apply (hm _).mpr
          constructor
          · obtain ⟨y,rfl⟩ := hy
            exact ht'' y
          · obtain ⟨x,rfl⟩ := hx
            exact hs x
        refine ⟨⟨W,(isAffineOpen_opensRange w).preimage D.inc⟩, hwz,
          pair_app D.exact_union f g hl ht ?_ ?_ ?_ _ ?_ ?_⟩
        · rw [D.over_i]; exact (Category.assoc _ _ _).trans D.base
        · rw [D.over_j]; unfold g; rw [Category.assoc, ← D.square.w,D.base]
        · rw [reassoc_of% ht', reassoc_of% hl', reassoc_of% D.sec_b, D.cartesian.w,reassoc_of% hl']
        · intro z hz
          apply (hm (i (f z))).mpr
          refine ⟨?_, hs _⟩
          rw [← Scheme.Hom.comp_apply,hl]
          exact ((hm z).mp hz).1
        · intro z hz
          apply (hm (j (g z))).mpr
          refine ⟨ht'' _, ?_⟩
          rw [← Scheme.Hom.comp_apply,ht]
          exact ((hm z).mp hz).2
      exact off_branch D.exact_union hy
    exact off_branch ((inf_comm _ _).trans D.exact_union) hx
  choose U hU hp using H
  apply HasRingHomProperty.of_iSup_eq_top (P := @Flat) U _ hp
  exact top_unique (fun z _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨z,hU z⟩)

end Gluing

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
