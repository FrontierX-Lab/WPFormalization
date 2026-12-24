import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedReferenceLengths
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Simultaneous marked readout with each child in the specified original
descriptor order and the exact physical lengths for the named half-sides. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.Local.CutTree
open WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (J : ClassicalBorderedSlices W₀)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "ce[" c "]" => (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
local notation "be[" c "]" => (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])
local notation "label[" c "]" =>
  original_chamber_ambient_cusp_label R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c])

local notation "vT[" I "," c "]" => (I).symm.vertexEquiv c
local notation "iT[" I "," c "]" => ((I).symm.boundaryIndexEquiv c).symm
local notation "eT[" I "," c "]" => (E[vT[I,c]]).trans (iT[I,c])

/-- The prescribed actual marked restrictions of all reference chambers are measurable
in the original descriptor order, with the prescribed physical lengths. -/
theorem exists_original_reference_marked_child_readout_reindex_of_markings
    (T : MulticurveCutData n r) (I : (D).Isomorphism T)
    (st : ∀ c, Stable (T.genus c) (T.boundaryCount c))
    (C₀ : BorderedWP.ZeroSliceIdentification P₀)
    (M : ∀ c : Fin T.components,
      CoreMarking (W₀.typeData (T.genus c) (T.boundaryCount c) (st c)).reference (Γ[vT[I,c]])
        (reindexPeripheral (W₀.typeData (T.genus c) (T.boundaryCount c) (st c)).referencePeripheral (eT[I,c]))
        (Q[vT[I,c]]) (B[vT[I,c]])) :
    let putZero := markedSlice P₀ (zeroFace n) ∘ C₀.marked.symm
    let x := markedReferenceLengths C₀ l (nativeReferencePSLAxis R.val l ∘ κ)
    ∃ f : MarkedClass P₀ → MarkedParameters W₀ T st,
      Measurable f ∧ (∀ p, (f p).1 = x p) ∧
      ∀ c : Fin T.components,
        let S := W₀.typeData (T.genus c) (T.boundaryCount c) (st c)
        ∃ (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator ((label[vT[I,c]]) j))
            (markedChamberDeckEmbedding (M c) (hSub[vT[I,c]])
              ((reindexPeripheral S.referencePeripheral (eT[I,c])).generator (Fin.castAdd _ j))))
          (hN : (interior (CoreCover.coreDomain (Deck (Γ[vT[I,c]])))).Nonempty),
          ∀ p,
            let u := originalChamberJointCoordinates J (st c) (eT[I,c]) (M c) (hSub[vT[I,c]]) hN (label[vT[I,c]]) hLabel
              (putZero p)
            u.1.val = T.boundaryLengths (x p).val c ∧
            ((J.typeSource _ _ (st c)).family.coordinates _
              (cutLengthFace T (f p).1 c).nonnegative).chart ((f p).2 c) = u.2 := by
  let putZero := markedSlice P₀ (zeroFace n) ∘ C₀.marked.symm
  let axes := nativeReferencePSLAxis R.val l ∘ κ
  let x := markedReferenceLengths C₀ l axes
  have h (c : Fin T.components) :=
    original_reference_chamber_coordinates_reindex_of_marking J R l κ hi hs hd hf P₀ (vT[I,c]) (st c)
      (iT[I,c]) (M c)
  choose hLabel hN hMeas hLen using h
  let U c p := originalChamberJointCoordinates J (st c) (eT[I,c]) (M c) (hSub[vT[I,c]]) (hN c)
    (label[vT[I,c]]) (hLabel c) (putZero p)
  let f p := markedCutOfJointCoordinates W₀ J T st (x p) (fun c => (U c p).2)
  have hPut : Measurable putZero :=
    ((continuous_markedSlice P₀ (zeroFace n)).comp C₀.marked.symm.continuous).measurable
  refine ⟨f,?_,fun _ => rfl,fun c => ⟨hLabel c,hN c,fun p => ?_⟩⟩
  · apply measurable_markedCutOfJointCoordinates W₀ J T st x (fun c p => (U c p).2)
    · exact measurable_markedReferenceLengths C₀ l axes
    · exact fun c => measurable_snd.comp ((hMeas c).comp hPut)
  · obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C₀.marked.symm p)
    have hρ' : BorderedWP.toMarkedClass ρ = C₀.marked.symm p := hρ
    let q : TotalRepresentation P₀ univ := ⟨(zeroFace n,ρ.val),ρ.property⟩
    have hp : C₀.marked (BorderedWP.toMarkedClass ρ) = p :=
      (congrArg C₀.marked hρ').trans (C₀.marked.apply_symm_apply p)
    have hPut' : putZero p = Quot.mk _ q := by
      change markedSlice P₀ (zeroFace n) (C₀.marked.symm p) = _
      rw [← hρ']
      rfl
    have hx : (x p).val = fun j => physicalLength (ρ.val.hom (axes j).deck) := by
      funext j
      change markedReferencePhysicalLength C₀ (axes j).deck p = _
      rw [← hp,markedReferencePhysicalLength_zero_rep]
    constructor
    · funext i
      change (U c p).1.val i = T.boundaryLengths (x p).val c i
      unfold U
      rw [hPut',hLen c q i]
      change (D).boundaryLengths (fun j => physicalLength (ρ.val.hom (axes j).deck)) (vT[I,c])
        (I.symm.boundaryIndexEquiv c i) = T.boundaryLengths (x p).val c i
      rw [← hx]
      exact congrFun (I.symm.boundaryLengths_reindex (x p).val c) i
    · exact Homeomorph.apply_symm_apply _ _

/-- Actual marked restrictions of all reference chambers are measurable
in the original descriptor order, with the prescribed physical lengths. -/
theorem exists_original_reference_marked_child_readout_reindex
    (T : MulticurveCutData n r) (I : (D).Isomorphism T)
    (st : ∀ c, Stable (T.genus c) (T.boundaryCount c))
    (C₀ : BorderedWP.ZeroSliceIdentification P₀) :
    let putZero := markedSlice P₀ (zeroFace n) ∘ C₀.marked.symm
    let x := markedReferenceLengths C₀ l (nativeReferencePSLAxis R.val l ∘ κ)
    ∃ f : MarkedClass P₀ → MarkedParameters W₀ T st,
      Measurable f ∧ (∀ p, (f p).1 = x p) ∧
      ∀ c : Fin T.components,
        let S := W₀.typeData (T.genus c) (T.boundaryCount c) (st c)
        ∃ (M : CoreMarking S.reference (Γ[vT[I,c]]) (reindexPeripheral S.referencePeripheral (eT[I,c]))
              (Q[vT[I,c]]) (B[vT[I,c]]))
          (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator ((label[vT[I,c]]) j))
            (markedChamberDeckEmbedding M (hSub[vT[I,c]])
              ((reindexPeripheral S.referencePeripheral (eT[I,c])).generator (Fin.castAdd _ j))))
          (hN : (interior (CoreCover.coreDomain (Deck (Γ[vT[I,c]])))).Nonempty),
          ∀ p,
            let u := originalChamberJointCoordinates J (st c) (eT[I,c]) M (hSub[vT[I,c]]) hN (label[vT[I,c]]) hLabel
              (putZero p)
            u.1.val = T.boundaryLengths (x p).val c ∧
            ((J.typeSource _ _ (st c)).family.coordinates _
              (cutLengthFace T (f p).1 c).nonnegative).chart ((f p).2 c) = u.2 := by
  have h (c : Fin T.components) :=
    exists_original_reference_chamber_coordinates_reindex J R l κ hi hs hd hf P₀ (vT[I,c]) (st c)
      (I.symm.genus_eq c) (iT[I,c])
  choose M hLabel hN hMeas hLen using h
  obtain ⟨f,hf,hLength,hRead⟩ := exists_original_reference_marked_child_readout_reindex_of_markings
    J R l κ hi hs hd hf P₀ T I st C₀ M
  refine ⟨f,hf,hLength,fun c => ?_⟩
  obtain ⟨hL,hCore,hChart⟩ := hRead c
  exact ⟨M c,hL,hCore,hChart⟩

end WP.V5.GenuineChildCut
