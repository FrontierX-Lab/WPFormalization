import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedRelativeTransport

/-! All extra cuts belong to the central component, even for interleaved old slots. -/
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

open RefinedComponent

theorem joint_extra_edge_central (o : PantsStarOrbit T g n k)
    (q : T.Orbit g n r) {ι : Fin k ↪ Fin r}
    (R : (T.cut q).Gluing ι (T.cut o.val)) (i : Fin r) (hi : i ∉ range ι) :
    R.vertexMap ((T.cut q).edgeVertex (i, 0)) =
      (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1)) := by
  classical
  let D := T.cut q
  by_contra hn
  let c := R.vertexMap (D.edgeVertex (i, 0))
  obtain ⟨j, hj⟩ := old_pants_exact_leaf o c hn
  obtain ⟨a, ha, hp, _⟩ :=
    moving_witness_pants_leaf_unchanged R (T.cut_stable q) j c hj
  have ha₀ : D.edgeVertex (i, 0) = a := (ha _).mp rfl
  have ha₁ : D.edgeVertex (i, 1) = a := (ha _).mp (R.deleted_same_vertex i hi).symm
  have hmem : i ∈ D.internalEdges {a} := by
    simp [MulticurveCutData.internalEdges, ha₀, ha₁]
  exact Finset.notMem_empty i (hp.no_internal ▸ hmem)

theorem witness_slot_bijection (o : PantsStarOrbit T g n k)
    (q : T.Orbit g n r) {ι : Fin k ↪ Fin r}
    (R : (T.cut q).Gluing ι (T.cut o.val)) {s : ℕ} :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    ∀ e : Fin s ≃ Fin (Fintype.card (Edge R c)),
      ∃ σ : Fin (k + s) ≃ Fin r, (∀ i, σ (retainedOldSlots k s i) = ι i) ∧
        ∀ i, σ (Fin.natAdd k i) = ((Fintype.equivFin (Edge R c)).symm (e i)).val := by
  intro c e
  let J := e.trans (Fintype.equivFin (Edge R c)).symm
  let f : Fin (k + s) → Fin r := Fin.append ι (fun i => (J i).val)
  have h₀ (i : Fin k) : f (Fin.castAdd s i) = ι i :=
    Fin.append_left ι (fun j => (J j).val) i
  have h₁ (i : Fin s) : f (Fin.natAdd k i) = (J i).val :=
    Fin.append_right ι (fun j => (J j).val) i
  have hf : Injective f := by
    intro x y
    revert x y
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_)
      · rw [h₀, h₀]
        exact fun he => congrArg (Fin.castAdd s) (ι.injective he)
      · rw [h₀, h₁]
        exact fun he => False.elim ((J j).property.1 ⟨i, he⟩)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_)
      · rw [h₁, h₀]
        exact fun he => False.elim ((J i).property.1 ⟨j, he.symm⟩)
      · rw [h₁, h₁]
        exact fun he => congrArg (Fin.natAdd k) (J.injective (Subtype.ext he))
  have hs : Surjective f := by
    intro i
    by_cases hi : i ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨_, h₀ j⟩
    let x : Edge R c := ⟨i, hi, joint_extra_edge_central o q R i hi⟩
    exact ⟨Fin.natAdd k (J.symm x), (h₁ _).trans (congrArg Subtype.val (J.apply_symm_apply x))⟩
  exact ⟨Equiv.ofBijective f ⟨hf, hs⟩, h₀, h₁⟩

end WP.V5.Stage1.LiteralCutTransplant
