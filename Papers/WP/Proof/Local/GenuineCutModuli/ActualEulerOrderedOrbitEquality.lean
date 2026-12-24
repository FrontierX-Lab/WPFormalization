import Papers.WP.Proof.Local.GenuineCutModuli.ActualEulerClassifiesOrderedOrbit

/-! The same ordered tuple determines exactly the same original orbit on the two sides. -/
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

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.GenuineChildCut WP.V5.Local.WordMinimum WP.V5.Local.Statements
open scoped UpperHalfPlane MatrixGroups

variable {B0 : SourceBundle A AC.complete_domain} {st : Stable g (n - k)}
    (S : ClassicalWPTypeSource B0 g (n - k) st)
    (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin (n - k) → ℝ} (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)

open private flip_image from Papers.WP.Proof.Local.GenuineCutModuli.ActualAllOrderedEdges

set_option maxHeartbeats 1700000 in
-- All positive and zero ranks, with no restriction on the number of components.
theorem physical_marked_ordered_orbit_eq (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) (γ : Fin n → PSL2)
    (hEuler : ∀ (t : T.Orbit g n (k + r)) (κ : Fin (k + r) → H.Primitive g n p.1)
      (ht : T.orbitMem t p.1 κ) (x : Fin (T.cut t).components),
      let K := (Cuts.cut t p.1 κ ht).piece x
      realizedEuler (A.model g n p.1).surface (K.point '' intrinsicInterior K.model)
        (2 - 2 * (K.model.genus : ℤ) - K.model.cusps - K.model.boundaries))
    (hγ : ∀ (t : T.Orbit g n (k + r)) (κ : Fin (k + r) → H.Primitive g n p.1)
      (ht : T.orbitMem t p.1 κ) (j : Fin n) (x : Fin (T.cut t).components),
      let K := (Cuts.cut t p.1 κ ht).piece x
      realizedDeckLoop (A.model g n p.1).surface (K.point '' intrinsicInterior K.model)
        (pslToIsometryHom (γ j)) → (T.cut t).cuspVertex j = x) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ))
      (q : PSL2), (∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (BorderedWP.markedImage ρ).val.group),
        Q.point (C.point ⟨projection (BorderedWP.markedImage ρ) x, ⟨x, hx, rfl⟩⟩) =
          (A.model g n p.1).surface.project (q • x)) →
    (∀ i : Fin k, 0 < L (Fin.castLE (by omega : k ≤ n-k) i)) →
    (∀ i : Fin k, SameBoundaryDeckClass (A.model g n p.1).surface
      ((A.model g n p.1).curves.representative (A.primitiveEquiv g n p.1 (p.2.val i))).deck.val
      (q * ρ.val.hom (S.referencePeripheral.generator (Fin.castLE (by omega : k ≤ n-k) i)) * q⁻¹)) →
    (∀ (i : Fin (n - k)) (j : {j : Fin n // (T.cut o.val).cuspVertex j = c}),
      (Fintype.equivFin ((T.cut o.val).Boundary c)).symm
          (pantsStarActualComplementLabels T o hn i) = Sum.inl j →
      SameBoundaryDeckClass (A.model g n p.1).surface (pslToIsometryHom (γ j.val))
        (q * ρ.val.hom (S.referencePeripheral.generator i) * q⁻¹)) →
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∀ a d : T.Orbit g (n - k) r,
        fixedBorderOrbitMember AC Cuts o hn p a (proj β) →
        markedOrderedDescriptor S l (T.cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
        a = d := by
  intro E c Q proj C q hp hpos hold hsurv β hi hs hd a d ha hm
  obtain ⟨t,ht,F,f,hF,hf,hχF,ha',hcusp⟩ :=
    physical_joint_vertex_euler AC Cuts o hn RG p (proj β) a ha
  obtain ⟨Z,k',hχZ,hk,hl,hd',hloop⟩ := marked_joint_euler_and_ends AC Cuts o hn S l ρ p C q hp
    hpos hold β hi hs hd d hm t ht
  have hc := physical_marked_component_number AC Cuts o hn S l ρ RG p C q hp β hi hs hd a d ha hm
  obtain ⟨V,flip,he,hv,hmatch⟩ := align_joint_vertices_with_labels a d hc F (fun j => Z (.inl j)) hF
    (fun _ _ h => Sum.inl.inj (Z.injective h)) (by
      intro i x
      simp only [hf,hk]
      let e j := (T.cut t).edgeVertex (Fin.natAdd k i,j)
      exact (flip_image e (f i) x).trans (flip_image e (k' i) x).symm)
    (id : Fin (n - k) → _) (by
      intro s y hy
      change Z (.inl y) = F ((T.cut a).cuspVertex s) at hy
      change y = (T.cut d).cuspVertex s
      rcases original_complement_label_cases o hn s with ⟨i,rfl⟩ | ⟨j,hj⟩
      · have hleaf := actual_leaf_joint_endpoint AC Cuts o p (proj β) t ht Z hl i
        refine same_nonleaf_endpoint Z
          (fun j => (T.cut t).edgeVertex (retainedOldSlots k r i,j)) hleaf ?_ (hd' i)
        obtain ⟨j,hj⟩ := ha' i
        exact ⟨j,hj.trans hy.symm⟩
      · have hh := hγ t _ ht j.val _ (hloop s _ (hsurv s j hj))
        exact Sum.inl.inj (Z.injective (hy.trans ((hcusp s j hj).symm.trans hh))))
  refine ordered_orbit_eq_of_euler a d V flip he hv ?_
  intro hr x
  let J := Cuts.cut t p.1 (Fin.append p.2.val (proj β)) ht
  have hmark := hχZ (V x)
  have hvx : Z (.inl (V x)) = F x := hmatch hr x
  rw [hvx] at hmark
  rw [← hχF x,ordered_vertex_euler_model _ _ (J.piece (F x)).model
    (J.genus_eq _) (J.cuspEquiv _) (J.halfSideEquiv _)]
  exact realizedEuler_unique (AC.complete_domain g n p.1) (hEuler t _ ht (F x)) hmark

end WP.V5.Stage1.LiteralCutTransplant
