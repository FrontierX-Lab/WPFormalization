import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedPhysicalEuler

/-! Recover vertex genera from the Euler numbers and all actual incidences. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}

open WP.V5.CompetingCuts

open WP.V5.GenuineChildCut

private theorem empty_rank_genus (a : T.Orbit g n r) (hr : ¬ Nonempty (Fin r))
    (x : Fin (T.cut a).components) : (T.cut a).genus x = g := by
  have heq (v : Fin (T.cut a).components) : x = v := by
    have hp := (T.cut_connected a).2 x (Finset.mem_univ _) v (Finset.mem_univ _)
    cases hp with
    | refl => rfl
    | tail _ ht => exact (hr ⟨ht.2.2.choose⟩).elim
  have hc : (T.cut a).components = 1 := by
    let : Unique (Fin (T.cut a).components) := ⟨⟨x⟩,fun i => (heq i).symm⟩
    simpa only [Fintype.card_fin] using Fintype.card_unique (α := Fin (T.cut a).components)
  have h : ∑ i, (T.cut a).genus i = (T.cut a).genus x := by
    apply Finset.sum_eq_single x
    · exact fun i _ hi => (hi (heq i).symm).elim
    · simp
  have hr' : r = 0 := Nat.eq_zero_of_not_pos (fun h => hr ⟨⟨0,h⟩⟩)
  have he := T.cut_euler a
  rw [h] at he
  omega

theorem ordered_orbit_eq_of_euler (a d : T.Orbit g n r)
    (V : Fin (T.cut a).components ≃ Fin (T.cut d).components) (f : Fin r → Bool)
    (he : ∀ i j, V ((T.cut a).edgeVertex (i, j)) =
      (T.cut d).edgeVertex (i, if f i then j.rev else j))
    (hc : ∀ i, V ((T.cut a).cuspVertex i) = (T.cut d).cuspVertex i)
    (hχ : Nonempty (Fin r) → ∀ x, orderedVertexEuler (T.cut a) x =
      orderedVertexEuler (T.cut d) (V x)) : a = d := by
  apply T.cut_classifies
  refine ⟨⟨V,f,?_,hc,he⟩⟩
  intro x
  by_cases hr : Nonempty (Fin r)
  · let e : Equiv.Perm (Fin r × Fin 2) :=
      { toFun := fun p => (p.1, if f p.1 then p.2.rev else p.2)
        invFun := fun p => (p.1, if f p.1 then p.2.rev else p.2)
        left_inv := fun p => by cases h : f p.1 <;> simp [h]
        right_inv := fun p => by cases h : f p.1 <;> simp [h] }
    have hb : (T.cut a).boundaryCount x = (T.cut d).boundaryCount (V x) := by
      apply Fintype.card_congr
      refine Equiv.sumCongr ((Equiv.refl (Fin n)).subtypeEquiv ?_) (e.subtypeEquiv ?_)
      · intro i
        change (T.cut a).cuspVertex i = x ↔ (T.cut d).cuspVertex i = V x
        rw [← hc]
        exact V.injective.eq_iff.symm
      · rintro ⟨i,j⟩
        change (T.cut a).edgeVertex (i, j) = x ↔
          (T.cut d).edgeVertex (i, if f i then j.rev else j) = V x
        rw [← he]
        exact V.injective.eq_iff.symm
    have h := hχ hr x
    unfold orderedVertexEuler at h
    rw [hb] at h
    omega
  · rw [empty_rank_genus a hr x,empty_rank_genus d hr (V x)]

end WP.V5.Stage1.LiteralCutTransplant
