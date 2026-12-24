import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeOriginalConditionalCatalogue
import Papers.WP.Proof.Local.DecoratedCut.Objects
import Papers.WP.Proof.RandomGeometry.PantsOrbitPartition

/-! The fixed-border Mirzakhani observable is a count of actual ordered
new curves on the original marked sample. Certificates for its labelled
cut are existential, so their multiplicity contributes no factor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Critical.DisjointPants WP.V5.Stage1.SupportFilling
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost
open scoped Classical BigOperators ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k ν : ℕ} (o : PantsStarOrbit T g n k) (hn : 2*k ≤ n)

abbrev FixedBorderPantsPoint := WP.V5.DecoratedCutCandidate.ActualOrbitPoint o.val

private def relativeEdgesInOrder {N a b : ℕ} (D : MulticurveCutData N a)
    (e : Fin b ≃ Fin a) : MulticurveCutData N b where
  components := D.components
  genus := D.genus
  cuspVertex := D.cuspVertex
  edgeVertex p := D.edgeVertex (e p.1,p.2)

/-- An ordered tuple of physical new curves with its actual cut and literal
original end labels. The certificate contains the geometric gluing and
interior lift, while the counted object is just the ordered tuple. -/
def fixedBorderOrbitMember (p : FixedBorderPantsPoint o) (a : T.Orbit g (n-k) ν)
    (γ : Fin ν → H.Primitive g n p.1) : Prop :=
  ∃ (m : ℕ) (q : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
    (τ : Fin (k+m) → H.Primitive g n p.1),
      T.orbitMem q p.1 τ ∧ (∀ j, τ (ι j) = p.2.val j) ∧
      ∃ (ho : T.orbitMem o.val p.1 (τ ∘ ι)) (R : (T.cut q).Gluing ι (T.cut o.val))
        (c : Fin (T.cut o.val).components)
        (hc : c = (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))),
        let C := (Cuts.cut o.val p.1 (τ ∘ ι) ho).piece c
        let Q := RefinedComponent.descriptor R c
        ∃ e : Fin ν ≃ Fin (Fintype.card (RefinedComponent.Edge R c)),
          Nonempty ((relativeEdgesInOrder
            (reindexRelativeEnds Q (pantsStarRelativeComplementLabels T o hn c hc)) e).Isomorphism (T.cut a)) ∧
          (∀ j, γ j = τ ((Fintype.equivFin (RefinedComponent.Edge R c)).symm (e j)).val) ∧
          ∀ j, (A.model g n p.1).curves.trace (A.primitiveEquiv g n p.1 (γ j)) ⊆
            C.point '' intrinsicInterior C.model

/-- The actual simple relative orbit count on a physical length simplex. -/
def fixedBorderOrbitSimplexCount (p : FixedBorderPantsPoint o) (a : T.Orbit g (n-k) ν)
    (B : ℝ) : ℝ≥0∞ :=
  Nat.card {γ : Fin ν → H.Primitive g n p.1 //
    fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ j,H.length (γ j)) ≤ B}

private theorem fixedBorderOrbitSimplex_finite (p : FixedBorderPantsPoint o)
    (a : T.Orbit g (n-k) ν) (B : ℝ) :
    Finite {γ : Fin ν → H.Primitive g n p.1 //
      fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ j,H.length (γ j)) ≤ B} := by
  let F := {γ : Fin ν → H.Primitive g n p.1 //
    fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ j,H.length (γ j)) ≤ B}
  let j : F → (Fin ν → (H.shortPrimitive p.1 B : Set (H.Primitive g n p.1))) := fun γ i =>
    ⟨γ.val i,(H.mem_shortPrimitive p.1 B (γ.val i)).2
      ((Finset.single_le_sum (f := fun j => H.length (γ.val j))
        (fun j _ => (H.length_pos (γ.val j)).le) (Finset.mem_univ i)).trans γ.property.2)⟩
  exact Finite.of_injective j (fun γ δ h => Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i))))

theorem one_le_fixedBorderOrbitSimplexCount (p : FixedBorderPantsPoint o)
    (a : T.Orbit g (n-k) ν) (γ : Fin ν → H.Primitive g n p.1) (B : ℝ)
    (hOrbit : fixedBorderOrbitMember AC Cuts o hn p a γ) (hBudget : (∑ j,H.length (γ j)) ≤ B) :
    1 ≤ fixedBorderOrbitSimplexCount AC Cuts o hn p a B := by
  have := fixedBorderOrbitSimplex_finite AC Cuts o hn p a B
  have : Nonempty {γ : Fin ν → H.Primitive g n p.1 //
      fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ j,H.length (γ j)) ≤ B} := ⟨⟨γ,hOrbit,hBudget⟩⟩
  unfold fixedBorderOrbitSimplexCount
  exact_mod_cast Nat.card_pos (α := {γ : Fin ν → H.Primitive g n p.1 //
    fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ j,H.length (γ j)) ≤ B})

/-- The fixed marked sample viewed as the existing original short-pants
catalogue when its physical waist lengths are bounded by `S`. -/
def fixedBorderOrderedTuple (p : FixedBorderPantsPoint o) (hg : 1 ≤ g) (S : ℝ)
    (hS : ∀ j, H.length (p.2.val j) ≤ S) : OrderedTuple T (r:=k) p.1 S :=
  ⟨pantsStarShortTupleToActual T hg p.1 S ⟨o,⟨p.2.val,p.2.property,hS⟩⟩,
    T.orbit_disjoint o.val p.1 p.2.val p.2.property⟩

/-- The count is positive for an actual one- or two-edge conditional
witness of a bad marked sample. All coordinates read the very same `p`. -/
theorem fixedBorderBadPants_pos_count
    (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) (l : SL2Lift (sourceDeck (A.model g n p.1).surface))
    (hg : 2 ≤ g) (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hx : ∀ j, H.length (p.2.val j) ≤ S)
    (hBad : let p₀ := fixedBorderOrderedTuple o p (by omega) S hx
      ∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) p.1 S l R
        ⟨p₀.val.val i,p₀.val.property.2 i⟩) :
    let hr : k ≤ n-k := by omega
    ∃ (ν : ℕ), ν ∈ Finset.Icc 1 2 ∧ ∃ (a : T.Orbit g (n-k) ν) (j : Fin k),
      (Nonempty (NumericBadRoot (T.cut a) 1) ∨
        cutOrbitHasFixedOldLeaf T a ⟨fun _ : Fin 1 => Fin.castLE hr j,fun b c _ => Subsingleton.elim b c⟩) ∧
      1 ≤ fixedBorderOrbitSimplexCount AC Cuts o hn p a (4*(S+(2*R+1))) := by
  dsimp only at hBad ⊢
  let p₀ := fixedBorderOrderedTuple o p (by omega) S hx
  obtain ⟨hn',q₀,leaf,m,q,ι,τ,hτ,ho,U,hm,hRead,γ,_,hPhys,_,_,hν,hBudget,hRoot,a,hIso,hMarker,_⟩ :=
    moving_edge_rejected_original_tuple_conditional_catalogue_witness AC Cuts RG p.1 S R l hg hS hR p₀ hBad
  have hEq : (τ ∘ ι) = p.2.val := funext hRead
  have ho' : T.orbitMem q₀.val p.1 p.2.val := hEq ▸ ho
  have hs : q₀ = o := Subtype.ext (orbitMem_unique T q₀.val o.val p.1 p.2.val ho' p.2.property)
  subst q₀
  let c := U.gluing.vertexMap U.vertex
  let ν := Fintype.card (RefinedComponent.Edge U.gluing c)
  let γ' (j : Fin ν) := τ ((Fintype.equivFin (RefinedComponent.Edge U.gluing c)).symm j).val
  have hCard : ν = m.val := hν
  have hν₁ : 0 < ν := hCard.symm ▸ hm
  have hν₂ : ν < 3 := hCard.symm ▸ m.isLt
  refine ⟨ν,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,a,U.marked,hMarker,?_⟩
  apply one_le_fixedBorderOrbitSimplexCount AC Cuts o hn p a γ'
  · refine ⟨m.val,q,ι,τ,hτ,hRead,ho,U.gluing,c,hRoot,Equiv.refl _,hIso,fun _ => rfl,?_⟩
    intro j
    let e := (Fintype.equivFin (RefinedComponent.Edge U.gluing c)).symm j
    let t : {e : Fin (k+m.val) // e ∉ range ι} := ⟨e.val,e.property.1⟩
    have h := hPhys t
    have hTrace := intrinsicPiece_trace_projection _ (γ t)
    rw [h.1] at hTrace
    have hIncl := hTrace.subset.trans (image_mono h.2.2.2)
    change _ ⊆ ((Cuts.cut o.val p.1 (τ ∘ ι) ho).piece c).point ''
      intrinsicInterior ((Cuts.cut o.val p.1 (τ ∘ ι) ho).piece c).model
    rw [show c = pantsLeafRoot (T.cut o.val) leaf U.marked from U.parent]
    exact hIncl
  · exact hBudget

end WP.V5.Stage1.LiteralCutTransplant
