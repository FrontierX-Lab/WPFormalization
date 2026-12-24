import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionNativeDescriptor
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionPrincipalMark
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeNestedChamber

/-! Construct an actual point in the original mixed marked slice by
cofinite completion and removal of the auxiliary pants. Each original
piece occurs in the same retained actual coarse chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.ActualCutFibre WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {a k r g : ℕ} (D : MulticurveCutData (a+k) r)
  (st : ∀ c : Fin D.components, WP.Stable (D.genus c) (D.boundaryCount c))
  (hg : WP.Stable g (a+k))
  (x : PositiveLengths r) (L : PositiveLengths k)
  (rho : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation
    (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
    (originalMixedPieceLengths D x.val L.val c))

local notation "P" => (W.typeData g (a+k) hg).referencePeripheral

include J in
/-- The original parent at the exact mixed length tuple carries, in its
actual coarse lift, the conjugates of the prescribed original pieces. The
original cofinite completion retains all named geodesic periods and signs. -/
theorem original_mixed_chambers_marked_sewing
    (hConn : D.ConnectedWithin Finset.univ)
    (hGen : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (twist : Fin r → ℝ) (root : Fin D.components) :
    ∃ (sur : BorderedWP.MarkedRepresentation (P) (Fin.append (fun _ : Fin a => 0) L.val))
      (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (r+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (mixedChamberCofiniteCompletion D).Isomorphism (cutData l.group κ hi hs hd hf β)),
        let I := mixedCompletionKeepWaists r k
        let c := nativeOrderedParentLabel l.group κ hi hs hd hf β I (E.vertexEquiv (Fin.castAdd k root))
        let C := orderedCut l.group (κ ∘ I)
        let w := GlobalFactory.lift l.group C
          ((componentEquiv l.group (κ ∘ I) (hi.comp I.injective)
            (fun i => hs (I i)) (fun i j h => hd (I i) (I j) (I.injective.ne h)) hf β).symm c)
        BorderedWP.markedImage sur = cutSurface Γ.val l C w ∧
        (∀ e : Fin r, Classes.length l.group (κ (Fin.castAdd k e)) = x.val e) ∧
        (∀ e : Fin k, Classes.length l.group (κ (Fin.natAdd r e)) = L.val e) ∧
        ∀ c : Fin D.components, ∃ d : PSL2,
          (Deck (BorderedWP.markedImage (rho c))).map (MulAut.conj d).toMonoidHom ≤
            Deck (BorderedWP.markedImage sur) := by
  obtain ⟨Γ,l,hDisc,hFree,κ,hi,hs,hd,hf,β,E,q,hx,hL,hFine⟩ :=
    original_mixed_chambers_native_completion_descriptor W J D st hConn x L rho twist root
  letI := hDisc
  letI := hFree
  obtain ⟨m,sur,hMark,hSur⟩ := native_mixed_completion_principal_mark D Γ l κ hi hs hd hf β hConn E root
    hGen (W.typeData g (a+k) hg).reference (P) (W.typeData g (a+k) hg).pants L.val hL
  refine ⟨sur,Γ,l,hDisc,hFree,κ,hi,hs,hd,hf,β,E,hSur,hx,hL,?_⟩
  intro c
  let I := mixedCompletionKeepWaists r k
  let parent := nativeOrderedParentLabel l.group κ hi hs hd hf β I
  let a := E.vertexEquiv (Fin.castAdd k root)
  let κc := κ ∘ I
  let η := componentEquiv l.group κc (hi.comp I.injective) (fun i => hs (I i))
    (fun i j h => hd (I i) (I j) (I.injective.ne h)) hf β
  let C := orderedCut l.group κc
  let w := GlobalFactory.lift l.group C (η.symm (parent a))
  obtain ⟨z,hz,hVertex,hDeck⟩ := hFine c
  obtain ⟨d,_hDom,hGroup⟩ :=
    native_ordered_nested_chamber_transport Γ.val l κ hi hs hd hf β I z hz
  rw [hVertex] at hGroup
  have hParent : parent (E.vertexEquiv (Fin.castAdd k c)) = parent a :=
    ((native_mixed_completion_coarse_chambers D l.group κ hi hs hd hf β hConn E).1 root
      (Fin.castAdd k c)).mpr ⟨c,rfl⟩ |>.symm
  change (Deck (cutSurface Γ.val l (orderedCut l.group κ) z)).map
      (MulAut.conj (d : PSL2)).toMonoidHom ≤
    Deck (cutSurface Γ.val l C
      (GlobalFactory.lift l.group C (η.symm (parent (E.vertexEquiv (Fin.castAdd k c)))))) at hGroup
  rw [hParent, ← hSur, hDeck, Subgroup.map_map] at hGroup
  have he : (MulAut.conj (d : PSL2)).toMonoidHom.comp
      (MulAut.conj (q (Fin.castAdd k c))).toMonoidHom =
      (MulAut.conj ((d : PSL2) * q (Fin.castAdd k c))).toMonoidHom := by
    ext b
    change (d : PSL2) * (q (Fin.castAdd k c) * b * (q (Fin.castAdd k c))⁻¹) * (d : PSL2)⁻¹ =
      ((d : PSL2) * q (Fin.castAdd k c)) * b * ((d : PSL2) * q (Fin.castAdd k c))⁻¹
    group
  rw [he] at hGroup
  exact ⟨(d : PSL2) * q (Fin.castAdd k c),hGroup⟩

#print axioms original_mixed_chambers_marked_sewing

end WP.V5.BoundaryRelabelProposal
