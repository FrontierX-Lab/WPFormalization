import Papers.WP.Proof.Local.GenuineCutModuli.ActualJointLabelTransport

/-! The retained half boundary is preserved even when both order and orientation change. -/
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

theorem pants_old_cuff_distinct_sides (o : PantsStarOrbit T g n k) (i : Fin k) :
    (T.cut o.val).edgeVertex (i, 0) ≠ (T.cut o.val).edgeVertex (i, 1) := by
  let I := pantsOrbitLabelIso T o
  have hd : I.vertexEquiv (0 : Fin (k + 1)) ≠ I.vertexEquiv i.succ :=
    I.vertexEquiv.injective.ne (Fin.succ_ne_zero i).symm
  let f := pantsOrbitLabel T o
  have h₀ := I.edge_eq i 0
  have h₁ := I.edge_eq i 1
  change I.vertexEquiv (0 : Fin (k + 1)) = _ at h₀
  have h := (pantsStar_edge_leaf_iff g n k f i (i, 1)).mpr rfl
  change I.vertexEquiv ((pantsCutGraph g n k f).edgeVertex (i, 1)) = _ at h₁
  rw [h] at h₁
  rw [h₀, h₁] at hd
  cases hf : I.flip i
  · simpa [hf] using hd
  · simpa [hf] using Ne.symm hd

theorem joint_reorder_preserves_old_sides (o : PantsStarOrbit T g n k)
    (q q' : T.Orbit g n r) {ι ι' : Fin k ↪ Fin r}
    (R : (T.cut q).Gluing ι (T.cut o.val)) (S : (T.cut q').Gluing ι' (T.cut o.val))
    (σ : Equiv.Perm (Fin r)) (L : (T.cut q).Gluing σ.toEmbedding (T.cut q'))
    (hσ : ∀ i, σ (ι' i) = ι i) (i : Fin k) (j : Fin 2) :
    L.vertexMap ((T.cut q).edgeVertex (ι i, if R.flip i then j.rev else j)) =
      (T.cut q').edgeVertex (ι' i, if S.flip i then j.rev else j) := by
  let V := fun b : Fin 2 => S.vertexMap ((T.cut q').edgeVertex (ι' i, b))
  have hne : V 0 ≠ V 1 := by
    have hd := pants_old_cuff_distinct_sides o i
    rw [S.edge_eq, S.edge_eq] at hd
    cases hf : S.flip i
    · simpa [V, hf] using hd
    · simpa [V, hf] using Ne.symm hd
  have hinj : Injective V := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hne, Ne.symm hne]
  let b := if R.flip i then j.rev else j
  let y := if L.flip (ι' i) then b.rev else b
  have hy : L.vertexMap ((T.cut q).edgeVertex (ι i, b)) = (T.cut q').edgeVertex (ι' i, y) := by
    rw [L.edge_eq]
    change _ = L.vertexMap ((T.cut q).edgeVertex (σ (ι' i), _))
    rw [hσ]
    cases h : L.flip (ι' i) <;> simp [y, h]
  have he : y = (if S.flip i then j.rev else j) := by
    apply hinj
    unfold V
    rw [← hy, joint_reorder_preserves_old_vertices o q q' R S σ L, ← S.edge_eq]
    exact (R.edge_eq i j).symm
  rw [← he]
  exact hy

end WP.V5.Stage1.LiteralCutTransplant
