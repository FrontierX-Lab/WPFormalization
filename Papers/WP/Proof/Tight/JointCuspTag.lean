import Papers.WP.Proof.Tight.JointCuspEmbed
import Papers.WP.Proof.Tight.JointCuspChamber

/-! Recover the ambient words of every cut boundary and the positions of
the simple child classes without forgetting the measured chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut.CuspTag

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.CuspLabels


open WP.V5.Stage1.CoherentLift WP.V5.Local.BasedCarrier

section Test
variable {n k : ℕ} {Δ : SurfaceGroup} {S : CofiniteSurfaceGroup}
  (P : PeripheralSystem Δ n) (u : Fin k → PSLAxis Δ) (D : MulticurveCutData n k)
  (c : Fin D.components) (Q : PeripheralSystem S.val (D.boundaryCount c))
  (j : Deck S.val →* Deck Δ)

def Side : Prop :=
  (∀ s : {i : Fin n // D.cuspVertex i = c},
    pslConjugateOrInverse (P.generator s.val)
      (j (Q.generator (Fintype.equivFin (D.Boundary c) (.inl s))))) ∧
  (∀ s : {i : Fin k × Fin 2 // D.edgeVertex i = c},
    pslConjugateOrInverse (u s.val.1).deck
      (j (Q.generator (Fintype.equivFin (D.Boundary c) (.inr s))))) ∧
  ∀ x : ActualSimpleOriginalCurve S.val, ∃ y : ActualSimpleOriginalCurve Δ,
    y.val.deck = j x.val.deck ∧
    ∀ i, Disjoint (pslAxisTrace Δ (u i)) (pslAxisTrace Δ y.val)

lemma transport (v : Fin k → PSLAxis Δ)
    (he : ∀ i, pslConjugateOrInverse (v i).deck (u i).deck) (h : Side P u D c Q j) :
    Side P v D c Q j := by
  refine ⟨h.1, fun s => pslConjugateOrInverse_equivalence.trans (he _) (h.2.1 s), ?_⟩
  intro x
  obtain ⟨y, hy, hyy⟩ := h.2.2 x
  refine ⟨y, hy, fun i => ?_⟩
  rw [← pslAxisTrace_eq_of_conjugateOrInverse (v i) (u i) (he i)]
  exact hyy i

lemma disjoint (t : Vertex Δ u) (y : PSLAxis Δ)
    (hy : range y.axis ⊆ componentRegion Δ u t) (i : Fin k) :
    Disjoint (pslAxisTrace Δ (u i)) (pslAxisTrace Δ y) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ h ⟨z, hz, rfl⟩
  obtain ⟨ho, _⟩ := hy hz
  exact ho (mem_iUnion.mpr ⟨i, h⟩)

lemma index {E : MulticurveCutData n k} (a : D.Isomorphism E) (s : D.Boundary c) :
    a.boundaryIndexEquiv c (Fintype.equivFin (D.Boundary c) s) =
      Fintype.equivFin (E.Boundary (a.vertexEquiv c)) (a.boundaryEquiv c s) :=
  congrArg (fun b => Fintype.equivFin (E.Boundary (a.vertexEquiv c)) (a.boundaryEquiv c b))
    ((Fintype.equivFin (D.Boundary c)).symm_apply_apply s)

end Test

universe u v w

section Tracking
variable {Ψ : PsiTheory} {WPG : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} WPG} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc} (W : ClassicalWPSource SB)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (ι : Fin k ↪ Fin r) (D : MulticurveCutData n k) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "Γ" => R.val
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "S" c:max => W.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "E" => orderedCut l.group (κ ∘ ι)
local notation "z" c:max =>
  FiniteCut.GlobalFactory.lift l.group E ((componentEquiv l.group (κ ∘ ι) gi gs gd hf β).symm c)
local notation "G₀" c:max => cutSurface Γ l E (z c)
local notation "L" c:max => orderedNativeMixedLift R l (κ ∘ ι) gi gs gd hf β c
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l E (z c) (G₀ c) (L c) rfl
local notation "ce" c:max => (Fintype.equivFin {j : Fin n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {i : Fin k × Fin 2 // (Q).edgeVertex i = c}).symm
local notation "PC" c:max => orderedNativeMixedCusps R l (κ ∘ ι) gi gs gd hf β c (ce c)
local notation "PB" c:max => orderedNativeMixedBoundary R l (κ ∘ ι) gi gs gd hf β c (be c)

local notation "axes" => nativeReferencePSLAxis Γ l ∘ (κ ∘ ι)
local notation "V" c:max => originalNativeRegluingChamber R l P (κ ∘ ι) gi gs gd hf c

set_option maxHeartbeats 2600000 in
-- Compare both component indexings and the equal-surface change of deck group.
theorem side (j : ∀ t : Fin D.components, Deck (S t).reference.val →* Deck Γ)
    (h : CuspChamber.Identified W R l P κ hi hs hd hf ι D st j) (t : Fin D.components) :
    Side P axes D t (S t).referencePeripheral (j t) := by
  obtain ⟨A, hA⟩ := h
  let c := A.vertexEquiv.symm t
  obtain ⟨N, hN⟩ := hA t
  let e := (A.symm.boundaryIndexEquiv t).symm
  rw [hN]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    let s' : {i : Fin n // (Q).cuspVertex i = c} :=
      ⟨s.val, (A.symm.cusp_eq s.val).symm.trans (congrArg A.symm.vertexEquiv s.property)⟩
    have hidx : e (Fintype.equivFin ((Q).Boundary c) (.inl s')) =
        Fintype.equivFin (D.Boundary t) (.inl s) :=
      (A.symm.boundaryIndexEquiv t).symm_apply_eq.mpr (index D t A.symm (.inl s)).symm
    have hw := original_reference_marked_chamber_cusp_word_reindex R l (κ ∘ ι) gi gs gd hf
      P c e (S t).referencePeripheral N s'
    rw [← hidx]
    exact hw
  · intro s
    let s' : {i : Fin k × Fin 2 // (Q).edgeVertex i = c} :=
      ⟨(s.val.1, if A.symm.flip s.val.1 then s.val.2.rev else s.val.2),
        (A.symm.edge_eq s.val.1 s.val.2).symm.trans (congrArg A.symm.vertexEquiv s.property)⟩
    have hidx : e (Fintype.equivFin ((Q).Boundary c) (.inr s')) =
        Fintype.equivFin (D.Boundary t) (.inr s) :=
      (A.symm.boundaryIndexEquiv t).symm_apply_eq.mpr (index D t A.symm (.inr s)).symm
    have hw := original_reference_marked_chamber_boundary_word_reindex R l (κ ∘ ι) gi gs gd hf
      P c e (S t).referencePeripheral N s'
    rw [← hidx]
    exact hw
  intro x
  let hSurface := original_native_regluing_chamber_surface R l P (κ ∘ ι) gi gs gd hf c
  let N' := N.equalSurface hSurface
  have hcore := original_native_regluing_chamber_interior_core R l P κ hi hs hd hf ι c
  obtain ⟨y, hy, hY⟩ := CuspEmbed.embedded axes (V c) N' hcore x
  refine ⟨y, ?_, disjoint axes (V c) y.val hY⟩
  rw [hy]
  apply Subtype.ext
  change (N'.equivalence x.val.deck : PSL2) = (N.equivalence x.val.deck : PSL2)
  simp only [N', CoreMarking.equalSurface_equivalence, MulEquiv.trans_apply, equalSurfaceDeck_coe]

end Tracking

end WP.V5.GenuineChildCut.CuspTag
end
