import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberSubgroupComparison
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChildRelativeCharts
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildRestrictionSurjective
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildRestrictionEquivariance
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedChildProductKernel

/-! Read the surjective original child action and its exact kernel
through the same marked complete child charts used by the measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels WP.V5.ReindexedCut
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof WP.V5.BoundaryRelabelProposal
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {WPG : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} WPG} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc} (W : ClassicalWPSource SB)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (Aut : GeometricMarkingGroup P)
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (i₀ : Fin r)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m" c:max => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer R l P κ hi hs hd hf c
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l F (z c) (G c) (m c) rfl
local notation "ce" c:max => (Fintype.equivFin {j : Fin n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {i : Fin r × Fin 2 // (Q).edgeVertex i = c}).symm
local notation "PC" c:max => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce c)
local notation "PB" c:max => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be c)
local notation "T" => referenceOrderedOrientedStabilizer Aut a

omit [DiscreteTopology l.group] in
include hs hd i₀ in
private theorem actual_oriented_cut_transport_of_given_representative (k : T) (f : Aut.geometricAut)
    (hClass : mappingClassOf P Aut f = k.val.val) :
    Nonempty (OriginalOrientedBasedCutTransport R a f.val) := by
  let : Aut.inner.Normal := Aut.inner_normal
  apply OriginalOrientedBasedCutTransport.exists_of_geometric P hsimple i₀ R.property.2 f.val
    ((Aut.geometric_mem _).mp f.property)
  intro i
  have h : mappingClassOf P Aut f • ConjClasses.mk (a i).deck = ConjClasses.mk (a i).deck := by
    rw [hClass]
    exact congrFun k.property i
  rw [markingClassOf_conjClass] at h
  obtain ⟨d,hConj⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
  exact ⟨d,hConj.symm⟩

variable (D : MulticurveCutData n r) (st : ∀ t, Stable (D.genus t) (D.boundaryCount t))

local notation "Stock" v:max => W.typeData (D.genus v) (D.boundaryCount v) (st v)
local notation "S" A:max c:max => Stock ((A).vertexEquiv c)
local notation "P₀" A:max c:max => (S A c).referencePeripheral
local notation "N" A:max c:max => (S A c).markingGroup
local notation "idx" A:max c:max => (A).boundaryIndexEquiv c
local notation "e" A:max c:max => (originalPieceCuspWallOrder Q c).trans (idx A c)
local notation "childToNative" M:max c:max => (M c).equivalence.trans (m c).equivalence.symm
local notation "J" M:max c:max => (childToNative M c).trans (I c)
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)

include i₀ in
/-- The same complete child markings implement the original surjective
restriction homomorphism, its chamberwise-inner kernel and its marked
holonomy action on each original child slice. -/
theorem exists_original_adapted_relative_child_kernel
    (A : (Q).Isomorphism D)
    (M : ∀ c : Fin (Q).components, CoreMarking (S A c).reference (G c)
      (reindexPeripheral (P₀ A c) (e A c)) (PC c) (PB c)) :
    ∃ φ : T →* (∀ v : Fin D.components, MappingClass (Stock v).referencePeripheral (Stock v).markingGroup),
      Surjective φ ∧
      (∀ v : Vertex Γ a, ¬IsCyclic (componentStabilizer Γ a v)) ∧
      (∀ (k : T) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
        (φ k = 1 ↔ ∀ v : Vertex Γ a, ∃ d : Deck Γ, ∀ b : Deck Γ,
          b • v = v → f.val b = d*b*d⁻¹)) ∧
      ∀ (k : T) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
        ∀ (c : Fin (Q).components) {L : Fin (D.boundaryCount (A.vertexEquiv c)) → ℝ}
          (B : BorderedWP.InversePrecompositionAction (P₀ A c) L (N A c))
          (ρ : Representation R) (x y : BorderedWP.MarkedRepresentation (P₀ A c) L),
          x.val = restrictMarkedHolonomy (embed M c) ρ →
          y.val = restrictMarkedHolonomy (embed M c) ⟨ρ.hom.comp f.val.symm.toMonoidHom⟩ →
          BorderedWP.toMarkedClass y = BorderedWP.move (P₀ A c) L B (φ k (A.vertexEquiv c)) (BorderedWP.toMarkedClass x) := by
  have hEmbed (c : Fin (Q).components) (b : Deck (S A c).reference.val) :
      ((J M c) b).val = (embed M c) b :=
    original_native_regluing_stabilizer_eq_complete_child_inclusion R l P κ hi hs hd hf c ((M c).equivalence b)
  let K (c : Fin (Q).components) := (M c).plane
  have hK (c : Fin (Q).components) : IsotopicToIdentity (K c) := (M c).oriented
  have hJ (c : Fin (Q).components) (b : Deck (S A c).reference.val) (x : ℍ) :
      K c ((b : PSL2) • x) = ((((I c) ((childToNative M c) b)).val : Deck Γ) : PSL2) • K c x := by
    change K c ((b : PSL2) • x) = (((J M c) b).val : PSL2) • K c x
    rw [hEmbed]
    exact (M c).equivariant b x
  have hWords (c : Fin (Q).components) (i : Fin (D.boundaryCount (A.vertexEquiv c))) :
      (∃ j : Fin n, pslConjugateOrInverse (P.generator j) ((J M c) ((P₀ A c).generator i)).val) ∨
        ∃ j : Fin r, pslConjugateOrInverse (a j).deck ((J M c) ((P₀ A c).generator i)).val := by
    let q : (Q).Boundary c ≃ Fin (D.boundaryCount (A.vertexEquiv c)) :=
      (Fintype.equivFin ((Q).Boundary c)).trans (idx A c)
    obtain ⟨b,rfl⟩ := q.surjective i
    rw [hEmbed]
    rcases b with b | b
    · exact Or.inl ⟨b.val,original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P
        c (idx A c) (P₀ A c) (M c) b⟩
    · exact Or.inr ⟨b.val.1,original_reference_marked_chamber_boundary_word_reindex R l κ hi hs hd hf P
        c (idx A c) (P₀ A c) (M c) b⟩
  have hRelative (c : Fin (Q).components) (g : (N A c).geometricAut) :=
    exists_original_relative_realization_for_reference_chamber_reindex W R l κ hi hs hd hf P c (st (A.vertexEquiv c))
      (A.genus_eq c).symm (e A c) (M c) g.val (by
        obtain ⟨hWords,geo,hGeo,hAct⟩ := ((N A c).geometric_mem _).mp g.property
        exact ⟨fun i => hWords ((e A c) i),geo,hGeo,hAct⟩)
  obtain ⟨φ₀,hOnto,hΦ⟩ := exists_original_child_product_restriction_surjective R l P Aut κ hi hs hd hf i₀
    (fun c => P₀ A c) (fun c => N A c) (fun c => childToNative M c) K hK hJ hWords hRelative
  let child (v : Fin D.components) := MappingClass (Stock v).referencePeripheral (Stock v).markingGroup
  let E := Equiv.piCongrLeft child A.vertexEquiv
  let reorder : (∀ c : Fin (Q).components, child (A.vertexEquiv c)) ≃* (∀ v : Fin D.components, child v) :=
    { toEquiv := E
      map_mul' := fun f g => by
        funext v
        obtain ⟨c,rfl⟩ := A.vertexEquiv.surjective v
        change E (f*g) (A.vertexEquiv c) = E f (A.vertexEquiv c)*E g (A.vertexEquiv c)
        simp only [E,Equiv.piCongrLeft_apply_apply,Pi.mul_apply] }
  let φ := reorder.toMonoidHom.comp φ₀
  have hRead (k : T) (c : Fin (Q).components) : φ k (A.vertexEquiv c) = φ₀ k c :=
    Equiv.piCongrLeft_apply_apply child A.vertexEquiv (φ₀ k) c
  refine ⟨φ,reorder.surjective.comp hOnto,?_,?_,?_⟩
  · exact original_native_regluing_stabilizers_noncyclic R l P κ hi hs hd hf
      (fun c => original_marked_chamber_stabilizer_noncyclic Γ a (V c) (S A c).reference (J M c))
  · intro k f hf'
    obtain ⟨transport⟩ := actual_oriented_cut_transport_of_given_representative R l P Aut κ hs hd i₀ k f hf'
    change reorder (φ₀ k) = 1 ↔ _
    rw [←reorder.map_one,reorder.injective.eq_iff]
    exact original_child_product_kernel_iff_chamberwise_inner R l P Aut κ hi hs hd hf i₀
      (fun c => P₀ A c) (fun c => N A c) (fun c => J M c) K hK hJ hWords φ₀ hΦ k f hf' transport
  · intro k f hf' c L B ρ x y hx hy
    obtain ⟨transport⟩ := actual_oriented_cut_transport_of_given_representative R l P Aut κ hs hd i₀ k f hf'
    obtain ⟨d,hd⟩ := transport.exists_return_deck hsimple i₀ (V c)
    rw [hRead,hΦ k f hf' transport c d hd]
    have hJ' : (CutTree.componentStabilizer Γ a (V c)).subtype.comp (J M c).toMonoidHom = embed M c :=
      MonoidHom.ext (hEmbed c)
    apply original_child_marked_class_restriction_equivariant a (P₀ A c) (N A c) (V c) (J M c)
      f.val transport.chambers transport.equivariant d hd B _ rfl ρ x y
    · exact hJ'.symm ▸ hx
    · exact hJ'.symm ▸ hy

end WP.V5.GenuineChildCut
