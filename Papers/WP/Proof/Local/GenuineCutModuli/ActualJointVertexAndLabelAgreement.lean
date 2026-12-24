import Papers.WP.Proof.Local.GenuineCutModuli.ActualOldLeafJointEndpoint

/-! Align the whole graph and any family of old labels with unique non-leaf incidence. -/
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

theorem align_joint_vertices_with_labels {X I : Type*} (a d : T.Orbit g n r)
    (hc : (T.cut a).components = (T.cut d).components)
    (f : Fin (T.cut a).components → X) (g' : Fin (T.cut d).components → X)
    (hf : Injective f) (hg' : Injective g')
    (h : ∀ i x, (∃ j, f ((T.cut a).edgeVertex (i, j)) = x) ↔
      ∃ j, g' ((T.cut d).edgeVertex (i, j)) = x)
    (s : I → Fin n)
    (hlabel : ∀ i : I, ∀ y, g' y = f ((T.cut a).cuspVertex (s i)) →
      y = (T.cut d).cuspVertex (s i)) :
    ∃ (V : Fin (T.cut a).components ≃ Fin (T.cut d).components) (flip : Fin r → Bool),
      (∀ i j, V ((T.cut a).edgeVertex (i, j)) =
        (T.cut d).edgeVertex (i, if flip i then j.rev else j)) ∧
      (∀ i, V ((T.cut a).cuspVertex (s i)) = (T.cut d).cuspVertex (s i)) ∧
      (Nonempty (Fin r) → ∀ v, g' (V v) = f v) := by
  classical
  by_cases hne : Nonempty (Fin r)
  · have hex (v : Fin (T.cut a).components) : ∃ w, g' w = f v := by
      obtain ⟨i,j,rfl⟩ := connected_vertex_on_edge a hne.some v
      obtain ⟨k,hk⟩ := (h i _).mp ⟨j,rfl⟩
      exact ⟨_,hk⟩
    choose V hV using hex
    have hin : Injective V := fun x y he => hf ((hV x).symm.trans
      ((congrArg g' he).trans (hV y)))
    have hsur : Surjective V := by
      intro w
      obtain ⟨i,j,rfl⟩ := connected_vertex_on_edge d hne.some w
      obtain ⟨k,hk⟩ := (h i _).mpr ⟨j,rfl⟩
      exact ⟨_,hg' ((hV _).trans hk)⟩
    choose flip he using fun i => two_sides_order
      (fun j => f ((T.cut a).edgeVertex (i, j)))
      (fun j => g' ((T.cut d).edgeVertex (i, j))) (h i)
    exact ⟨Equiv.ofBijective V ⟨hin,hsur⟩,flip,
      fun i j => hg' ((hV _).trans (he i j)),fun i => hlabel i _ (hV _),fun _ => hV⟩
  · refine ⟨finCongr hc,fun _ => false,fun i => False.elim (hne ⟨i⟩),?_,fun h => (hne h).elim⟩
    have heq (u v : Fin (T.cut d).components) : u = v := by
      have hp := (T.cut_connected d).2 u (Finset.mem_univ _) v (Finset.mem_univ _)
      cases hp with
      | refl => rfl
      | tail _ ht => exact (hne ⟨ht.2.2.choose⟩).elim
    exact fun _ => heq _ _

end WP.V5.Stage1.LiteralCutTransplant
