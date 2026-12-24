import Papers.WP.Proof.Tight.JointCuspCarry

/-! The native measured chart supplies the full coverage and gluing properties. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut.CuspRecover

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

open MulAction CuspCarry

section Pull
variable {R S : CofiniteSurfaceGroup} {n k : ℕ}
  (P : PeripheralSystem R.val n) (u : Fin k → PSLAxis R.val)
  (D : MulticurveCutData n k) (c : Fin D.components)
  (Q : PeripheralSystem S.val (D.boundaryCount c)) (j : Deck S.val →* Deck R.val)

set_option maxHeartbeats 1200000 in
-- A nonperipheral pullback would embed as a disjoint axis with the same trace as the seam.
theorem peripheral (hs : IsSimpleCut R.val u) (ht : CuspTag.Side P u D c Q j)
    {Γ : SurfaceGroup} {m r : ℕ} {U : PeripheralSystem Γ m} {B : BoundarySystem Γ r}
    (e : Fin (m + r) ≃ Fin (D.boundaryCount c))
    (N : CoreMarking S Γ (reindexPeripheral Q e) U B)
    (hSub : Deck Γ ≤ Deck R.val) (hN : j = markedChamberDeckEmbedding N hSub)
    (i : Fin k) (d : Deck R.val) (x : Deck S.val)
    (hx : j x = d * (u i).deck * d⁻¹) :
    ∃ s : {a : Fin k × Fin 2 // D.edgeVertex a = c}, s.val.1 = i ∧
      pslConjugateOrInverse x (Q.generator (Fintype.equivFin (D.Boundary c) (.inr s))) := by
  have hu : pslConjugateOrInverse (u i).deck (j x) := ⟨d, Or.inl hx⟩
  have hp : ∃ a, pslConjugateOrInverse (Q.generator a) x := by
    have h := hx
    rw [hN] at h
    obtain ⟨b, hb, hS⟩ :=
      PantsVertex.simple_axis hSub (N.equivalence x) d (u i) (hs.1 i) h
    by_cases hv : ∃ t, pslConjugateOrInverse (B.axis t).deck b.deck
    · obtain ⟨t, ht⟩ := hv
      rw [hb] at ht
      have hh := pslConjugateOrInverse_map N.equivalence.symm
        (pslConjugateOrInverse_equivalence.trans (N.boundary_labels t) ht)
      rw [N.equivalence.symm_apply_apply, N.equivalence.symm_apply_apply] at hh
      exact ⟨e (Fin.natAdd m t), hh⟩
    obtain ⟨a, ha, hA⟩ := original_chamber_core_marking_pulls_back_simple_waist
      N b hS (not_exists.mp hv)
    rw [hb, N.equivalence.symm_apply_apply] at ha
    obtain ⟨y, hy, hd⟩ := ht.2.2 ⟨a, hA⟩
    change y.val.deck = j a.deck at hy
    rw [ha] at hy
    have he := pslAxisTrace_eq_of_conjugateOrInverse (u i) y.val
      (show pslConjugateOrInverse (u i).deck y.val.deck from hy.symm ▸ hu)
    have hm : projection R.val (y.val.axis 0) ∈ pslAxisTrace R.val y.val :=
      ⟨_, mem_range_self _, rfl⟩
    exact (Set.disjoint_left.mp (hd i) (he ▸ hm) hm).elim
  obtain ⟨a, ha⟩ := hp
  have hq := pslConjugateOrInverse_equivalence.trans hu
    (pslConjugateOrInverse_equivalence.symm (CuspTransfer.conjugate j ha))
  let f := Fintype.equivFin (D.Boundary c)
  obtain ⟨s, rfl⟩ := f.surjective a
  rcases s with s | s
  · exact (PantsVertex.separate P s.val (u i)
      (pslConjugateOrInverse_equivalence.trans (ht.1 s)
        (pslConjugateOrInverse_equivalence.symm hq))).elim
  have hh := pslConjugateOrInverse_equivalence.trans (ht.2.1 s)
    (pslConjugateOrInverse_equivalence.symm hq)
  have hi := PantsVertex.distinct P u hs (.inr s.val.1) (.inr i) hh
  exact ⟨s, Sum.inr.inj hi, pslConjugateOrInverse_equivalence.symm ha⟩

end Pull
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

set_option maxHeartbeats 3600000 in
-- Cut vertices come from the chosen mixed lifts, with the native vertex indexing transported by A.
theorem recover (j : ∀ t : Fin D.components, Deck (S t).reference.val →* Deck Γ)
    (h : CuspChamber.Identified W R l P κ hi hs hd hf ι D st j) :
    Ready axes D (fun c => (S c).reference) (fun c => (S c).referencePeripheral) j := by
  classical
  have ht := CuspTag.side W R l P κ hi hs hd hf ι D st j h
  obtain ⟨A, hA⟩ := h
  let B := fun t => V (A.vertexEquiv.symm t)
  have ho (v : Vertex Γ axes) : ∃ c, ∃ d : Deck Γ, v = d • B c := by
    obtain ⟨a, d, hd⟩ := exists_original_native_regluing_vertex_orbit R l P
      (κ ∘ ι) gi gs gd hf v
    refine ⟨A.vertexEquiv a, d, ?_⟩
    unfold B
    rw [A.vertexEquiv.symm_apply_apply]
    exact hd
  have hSimple := nativeReferencePSLAxes_simple Γ l (κ ∘ ι) gs gd
  have hu (i j) (d : Deck Γ) (hd : d • B i = B j) : i = j := by
    let J := componentEquiv l.group (κ ∘ ι) gi gs gd hf β
    have hF : E = orderedCut l.group (prescribedNativeTuple Γ l axes) := by
      rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l (κ ∘ ι)]
    let Z := (A.vertexEquiv.symm.trans J.symm).trans
      ((Equiv.cast (congrArg (FiniteCut.GlobalFactory.Components l.group) hF)).trans
        (originalNativeCutDownstairsVertexEquiv Γ l axes))
    let _ : Fintype (DownstairsVertex Γ axes) := Fintype.ofEquiv _ Z
    let d₀ := downstairsComponent Γ axes
    have hf' : Surjective (d₀ ∘ B) := by
      intro c
      obtain ⟨v, rfl⟩ := downstairsComponent_surjective Γ axes c
      obtain ⟨t, a, ha⟩ := ho v
      exact ⟨t, (CutTree.Classical.downstairs_component_orbit Γ axes hSimple _ _).mpr
        ⟨a, ha.symm⟩⟩
    have hb := (Fintype.bijective_iff_surjective_and_card (d₀ ∘ B)).mpr
      ⟨hf', Fintype.card_congr Z⟩
    exact hb.1 ((CutTree.Classical.downstairs_component_orbit Γ axes hSimple _ _).mpr
      ⟨d, hd⟩)
  constructor
  · apply coverage _ _ _ _ B ho
    intro t y hy
    let c := A.vertexEquiv.symm t
    obtain ⟨N, hN⟩ := hA t
    let hSurface := original_native_regluing_chamber_surface R l P (κ ∘ ι) gi gs gd hf c
    let N' := N.equalSurface hSurface
    have hcore := original_native_regluing_chamber_interior_core R l P κ hi hs hd hf ι c
    obtain ⟨v, hv⟩ := CuspEmbed.recovered axes (V c) N' hcore y hy
    refine ⟨v, ?_⟩
    rw [hN, hv]
    apply Subtype.ext
    change (N'.equivalence v.val.deck : PSL2) = (N.equivalence v.val.deck : PSL2)
    simp only [N', CoreMarking.equalSurface_equivalence, MulEquiv.trans_apply, equalSurfaceDeck_coe]
  have hJ (t) : ∃ F : Deck (S t).reference.val ≃* stabilizer (Deck Γ) (B t),
      ∀ x, (F x).val = j t x := by
    let c := A.vertexEquiv.symm t
    obtain ⟨N, hN⟩ := hA t
    let I := originalNativeRegluingStabilizer R l P (κ ∘ ι) gi gs gd hf c
    let F := N.equivalence.trans ((L c).equivalence.symm.trans I)
    refine ⟨F, fun x => ?_⟩
    rw [hN]
    exact original_native_regluing_stabilizer_eq_complete_child_inclusion
      R l P (κ ∘ ι) gi gs gd hf c _
  choose J hj using hJ
  apply CuspCarry.extend _ _ _ _ _ B ho hu hSimple J hj
  intro t i d x hx
  obtain ⟨N, hN⟩ := hA t
  exact peripheral P axes D t (S t).referencePeripheral (j t) hSimple (ht t) _ N _ hN i d x hx

end Tracking
end WP.V5.GenuineChildCut.CuspRecover
end
