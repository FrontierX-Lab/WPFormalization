import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedPhysicalRetainedLabels

/-! The old leaf still occupies one endpoint in the joint cut. -/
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

variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
open WP.Critical.ShortConfiguration

open RefinedComponent
open private relativeEdgesInOrder from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

theorem actual_leaf_joint_endpoint
    (p : FixedBorderPantsPoint o) (γ : Fin r → H.Primitive g n p.1)
    (t : T.Orbit g n (k + r)) (ht : T.orbitMem t p.1 (Fin.append p.2.val γ))
    {X : Type*} :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let J := Cuts.cut t p.1 (Fin.append p.2.val γ) ht
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    ∀ Z : (X ⊕ {i // i ≠ c}) ≃ Fin (T.cut t).components,
      (∀ i : {i // i ≠ c}, (E.piece i.val).point '' intrinsicInterior (E.piece i.val).model =
        (J.piece (Z (.inr i))).point '' intrinsicInterior (J.piece (Z (.inr i))).model) →
      ∀ i : Fin k, ∃ (u : {i // i ≠ c}) (j : Fin 2),
        (T.cut t).edgeVertex (retainedOldSlots k r i,j) = Z (.inr u) := by
  intro E J c Z hl i
  let I := pantsOrbitLabelIso T o
  let u : {i // i ≠ c} := ⟨I.vertexEquiv i.succ,I.vertexEquiv.injective.ne (Fin.succ_ne_zero i)⟩
  let z := if I.flip i then (1 : Fin 2).rev else 1
  have he : (T.cut o.val).edgeVertex (i,z) = u.val := by
    have h := I.edge_eq i 1
    change I.vertexEquiv ((pantsCutGraph g n k (pantsOrbitLabel T o)).edgeVertex (i,1)) = _ at h
    rw [(pantsStar_edge_leaf_iff g n k (pantsOrbitLabel T o) i (i,1)).mpr rfl] at h
    exact h.symm
  let M := A.model g n p.1
  let a := A.primitiveEquiv g n p.1 (p.2.val i)
  let y := (M.curves.representative a).axis 0
  have hy : M.surface.project y ∈ M.curves.trace a := ⟨y,mem_range_self 0,rfl⟩
  have h : M.surface.project y ∈ closure
      ((E.piece u.val).point '' intrinsicInterior (E.piece u.val).model) :=
    (joint_cut_contact_readout AC Cuts o.val _ _ p.2.property i hy _).mpr ⟨z,he⟩
  rw [hl u] at h
  have ha : M.surface.project y ∈ M.curves.trace (A.primitiveEquiv g n p.1
      (Fin.append p.2.val γ (retainedOldSlots k r i))) := by
    rw [show Fin.append p.2.val γ (retainedOldSlots k r i) = p.2.val i from Fin.append_left _ _ _]
    exact hy
  exact ⟨u,(joint_cut_contact_readout AC Cuts t _ _ ht _ ha _).mp h⟩

theorem same_nonleaf_endpoint {X Y W : Type*} (Z : (X ⊕ Y) ≃ W) (e : Fin 2 → W)
    (hl : ∃ y j, e j = Z (.inr y)) {a b : X}
    (ha : ∃ j, e j = Z (.inl a)) (hb : ∃ j, e j = Z (.inl b)) : a = b := by
  obtain ⟨y,j,hj⟩ := hl
  obtain ⟨i,hi⟩ := ha
  obtain ⟨l,hl⟩ := hb
  have hij : i ≠ j := fun h => Sum.inl_ne_inr (Z.injective
    (hi.symm.trans ((congrArg e h).trans hj)))
  have hlj : l ≠ j := fun h => Sum.inl_ne_inr (Z.injective
    (hl.symm.trans ((congrArg e h).trans hj)))
  have hil : i = l := by omega
  exact Sum.inl.inj (Z.injective (hi.symm.trans ((congrArg e hil).trans hl)))

end WP.V5.Stage1.LiteralCutTransplant
