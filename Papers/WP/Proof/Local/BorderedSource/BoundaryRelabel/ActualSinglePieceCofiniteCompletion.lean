import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionNativeDescriptor

/-! Attach actual pairs of pants to the ordered positive boundaries of
one original mixed surface, retaining its own convex-core deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.ActualCutFibre WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

private abbrev singleMixedPiece (g n : ℕ) : MulticurveCutData n 0 where
  components := 1
  genus := fun _ => g
  cuspVertex := fun _ => 0
  edgeVertex := fun p => p.1.elim0

private def singleMixedBoundaryEquiv (g n : ℕ) (c : Fin (singleMixedPiece g n).components) :
    (singleMixedPiece g n).Boundary c ≃ Fin n where
  toFun
    | .inl p => p.val
    | .inr p => p.val.1.elim0
  invFun i := .inl ⟨i,Subsingleton.elim _ _⟩
  left_inv := by
    rintro (p | p)
    · rfl
    · exact p.val.1.elim0
  right_inv _ := rfl

private theorem singleMixedPiece_count (g n : ℕ) (c : Fin (singleMixedPiece g n).components) :
    (singleMixedPiece g n).boundaryCount c = n :=
  (Fintype.card_congr (singleMixedBoundaryEquiv g n c)).trans (Fintype.card_fin n)

private theorem singleMixedPiece_connected (g n : ℕ) :
    (singleMixedPiece g n).ConnectedWithin Finset.univ := by
  refine ⟨⟨0,Finset.mem_univ 0⟩,fun i _ j _ => ?_⟩
  have h : i = j := Subsingleton.elim _ _
  exact h ▸ Relation.ReflTransGen.refl

private def emptyPositiveLengths : PositiveLengths 0 := ⟨fun i => i.elim0,fun i => i.elim0⟩

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)

variable {g a k : ℕ} (hs : Stable g (a+k))
  (L : PositiveLengths k)
  (rho : BorderedWP.MarkedRepresentation (W.typeData g (a+k) hs).referencePeripheral
    (Fin.append (fun _ : Fin a => 0) L.val))

private theorem retarget_single_mixed_piece {m : ℕ} (hm : m = a+k)
    (st : Stable g m) (e : Fin m ≃ Fin (a+k)) (M : Fin m → ℝ)
    (hM : M = Fin.append (fun _ : Fin a => 0) L.val ∘ e) :
    ∃ tau : BorderedWP.MarkedRepresentation (W.typeData g m st).referencePeripheral M,
      Deck (BorderedWP.markedImage tau) = Deck (BorderedWP.markedImage rho) := by
  subst m M
  let P := (W.typeData g (a+k) hs).referencePeripheral
  obtain ⟨r⟩ := nonempty_peripheralRelabelling P e
  let tau := r.move P (Fin.append (fun _ : Fin a => 0) L.val) rho
  refine ⟨tau,?_⟩
  ext y
  change (∃ b, rho.val.hom (r.deck b) = y) ↔ ∃ b, rho.val.hom b = y
  exact ⟨fun ⟨b,hb⟩ => ⟨r.deck b,hb⟩,fun ⟨b,hb⟩ =>
    ⟨r.deck.symm b,by rwa [r.deck.apply_symm_apply]⟩⟩

/-- Complete the original mixed marked piece by genuine two-cusp pants
of exactly the required positive boundary lengths. -/
theorem actual_single_mixed_piece_cofinite_completion_rooted_of_two_cusp_pants
    (hPants : HasMarkedTwoCuspPants W) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (0+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hS : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤)
        (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (mixedChamberCofiniteCompletion (a := a) (k := k) (singleMixedPiece g (a+k))).Isomorphism
          (cutData l.group κ hi hS hD hf β)),
        (∀ i : Fin k, Classes.length l.group (κ (Fin.natAdd 0 i)) = L.val i) ∧
        ∃ (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)),
          componentEquiv l.group κ hi hS hD hf β (factoryVertex l.group (orderedCut l.group κ) z hz) =
            E.vertexEquiv (Fin.castAdd k 0) ∧
          Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
            Deck (BorderedWP.markedImage rho) := by
  let D := singleMixedPiece g (a+k)
  have st (c : Fin D.components) : Stable (D.genus c) (D.boundaryCount c) := by
    change Stable g (D.boundaryCount c)
    rw [singleMixedPiece_count g (a+k) c]
    exact hs
  have hChoice (c : Fin D.components) : ∃ tau : BorderedWP.MarkedRepresentation
      (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
      (originalMixedPieceLengths D emptyPositiveLengths.val L.val c),
      Deck (BorderedWP.markedImage tau) = Deck (BorderedWP.markedImage rho) := by
    let e := (Fintype.equivFin (D.Boundary c)).symm.trans (singleMixedBoundaryEquiv g (a+k) c)
    apply retarget_single_mixed_piece W hs L rho (singleMixedPiece_count g (a+k) c) (st c) e
    funext i
    set p := (Fintype.equivFin (D.Boundary c)).symm i with hp
    change originalMixedBoundaryLength D c emptyPositiveLengths.val L.val p =
      Fin.append (fun _ : Fin a => 0) L.val (singleMixedBoundaryEquiv g (a+k) c p)
    cases p with
    | inl j => rfl
    | inr j => exact j.val.1.elim0
  choose tau hTau using hChoice
  obtain ⟨Γ,l,hDisc,hFree,κ,hi,hS,hD,hf,β,E,q,hq,_,hL,hGroups⟩ :=
    original_mixed_chambers_native_completion_descriptor_rooted_of_two_cusp_pants W D hPants st
      (singleMixedPiece_connected g (a+k))
      emptyPositiveLengths L tau (fun i => i.elim0) 0
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  obtain ⟨z,hz,hVertex,hGroup⟩ := hGroups 0
  have hOne : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by ext d; simp
  rw [hTau 0,hq,hOne,Subgroup.map_id] at hGroup
  exact ⟨Γ,l,hDisc,hFree,κ,hi,hS,hD,hf,β,E,hL,z,hz,hVertex,hGroup⟩

include J in
/-- The same actual mixed group occurs as a true cut chamber of an
original cofinite quotient, all attached waist periods retained. -/
theorem actual_single_mixed_piece_cofinite_completion_rooted :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (0+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hS : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤)
        (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (mixedChamberCofiniteCompletion (a := a) (k := k) (singleMixedPiece g (a+k))).Isomorphism
          (cutData l.group κ hi hS hD hf β)),
        (∀ i : Fin k, Classes.length l.group (κ (Fin.natAdd 0 i)) = L.val i) ∧
        ∃ (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)),
          componentEquiv l.group κ hi hS hD hf β (factoryVertex l.group (orderedCut l.group κ) z hz) =
            E.vertexEquiv (Fin.castAdd k 0) ∧
          Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
            Deck (BorderedWP.markedImage rho) :=
  actual_single_mixed_piece_cofinite_completion_rooted_of_two_cusp_pants W hs L rho
    (hasMarkedTwoCuspPants_of_classicalBorderedSlices W J)

#print axioms actual_single_mixed_piece_cofinite_completion_rooted

include J in
/-- The same actual mixed group occurs as a true cut chamber of an
original cofinite quotient, all attached waist periods retained. -/
theorem actual_single_mixed_piece_cofinite_completion :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (0+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hS : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤)
        (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (mixedChamberCofiniteCompletion (a := a) (k := k) (singleMixedPiece g (a+k))).Isomorphism
          (cutData l.group κ hi hS hD hf β)),
        (∀ i : Fin k, Classes.length l.group (κ (Fin.natAdd 0 i)) = L.val i) ∧
        ∃ (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)) (q : PSL2),
          componentEquiv l.group κ hi hS hD hf β (factoryVertex l.group (orderedCut l.group κ) z hz) =
            E.vertexEquiv (Fin.castAdd k 0) ∧
          Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
            (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom := by
  obtain ⟨Γ,l,hDisc,hFree,κ,hi,hS,hD,hf,β,E,hL,z,hz,hV,hGroup⟩ :=
    actual_single_mixed_piece_cofinite_completion_rooted W J hs L rho
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  have hOne : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by ext d; simp
  refine ⟨Γ,l,hDisc,hFree,κ,hi,hS,hD,hf,β,E,hL,z,hz,1,hV,?_⟩
  rwa [hOne,Subgroup.map_id]

#print axioms actual_single_mixed_piece_cofinite_completion

end WP.V5.BoundaryRelabelProposal
