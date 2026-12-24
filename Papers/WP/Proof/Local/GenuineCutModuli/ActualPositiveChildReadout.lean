import Papers.WP.Proof.Local.GenuineCutModuli.ActualInheritedPositiveBoundary
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointRepresentationReadout
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct

/-! The original chamber restrictions on a fixed face, in the ordered child coordinates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.Local.CutTree
open WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

theorem inheritedCutLengths_reindex {n r : ℕ} {D T : MulticurveCutData n r}
    (f : D.Isomorphism T) (L : Fin n → ℝ) (x : Fin r → ℝ) (c : Fin D.components) :
    inheritedCutLengths T (f.vertexEquiv c) L x ∘ f.boundaryIndexEquiv c =
      inheritedCutLengths D c L x := by
  funext i
  have hi : (Fintype.equivFin (T.Boundary (f.vertexEquiv c))).symm
      (f.boundaryIndexEquiv c i) =
      f.boundaryEquiv c ((Fintype.equivFin (D.Boundary c)).symm i) := by
    exact (Fintype.equivFin (T.Boundary (f.vertexEquiv c))).symm_apply_apply _
  simp only [Function.comp_apply, inheritedCutLengths, hi]
  generalize (Fintype.equivFin (D.Boundary c)).symm i = b
  cases b <;> rfl

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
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

set_option maxHeartbeats 1300000 in
-- The joint chart is reindexed at each child, including the inherited boundary slots.
set_option maxRecDepth 4800 in
-- Restriction of the native marked representation expands dependent chamber indices.
theorem exists_positive_reference_child_readout
    (T : MulticurveCutData n r) (I : (D).Isomorphism T)
    (st : ∀ c, Stable (T.genus c) (T.boundaryCount c))
    {Z : Set (Fin n)} (L : LengthFace n Z)
    (M : ∀ c : Fin T.components,
      CoreMarking (W₀.typeData (T.genus c) (T.boundaryCount c) (st c)).reference (Γ[vT[I,c]])
        (reindexPeripheral
          (W₀.typeData (T.genus c) (T.boundaryCount c) (st c)).referencePeripheral (eT[I,c]))
        (Q[vT[I,c]]) (B[vT[I,c]])) :
    ∃ U : BorderedWP.MarkedClass P₀ L.val → CutFNPositiveChildren T,
      Measurable U ∧
      ∀ (ρ : BorderedWP.MarkedRepresentation P₀ L.val) (c : Fin T.components),
        let S := W₀.typeData (T.genus c) (T.boundaryCount c) (st c)
        let x (j : Fin r) := physicalLength (ρ.val.hom (nativeReferencePSLAxis R.val l (κ j)).deck)
        let A := inheritedCutLengths T c L.val x
        ∃ (hA : ∀ j, 0 ≤ A j) (σ : BorderedWP.MarkedRepresentation S.referencePeripheral A),
          σ.val = restrictMarkedHolonomy (markedChamberDeckEmbedding (M c) (hSub[vT[I,c]])) ρ.val ∧
          ((J.typeSource _ _ (st c)).family.coordinates A hA).chart (BorderedWP.toMarkedClass σ) =
            U (BorderedWP.toMarkedClass ρ) c := by
  have h (c : Fin T.components) :=
    positive_reference_chamber_coordinates_reindex_of_marking J R l κ hi hs hd hf P₀ Z
      (vT[I,c]) (st c) (iT[I,c]) (M c)
  choose hLabel hN hMeas hLen using h
  let V c := originalChamberJointCoordinates J (st c) (eT[I,c]) (M c) (hSub[vT[I,c]]) (hN c)
    (label[vT[I,c]]) (hLabel c) (Z := Z)
  let U : BorderedWP.MarkedClass P₀ L.val → CutFNPositiveChildren T :=
    fun p c => (V c (markedSlice P₀ L p)).2
  refine ⟨U,Measurable.of_eval (fun c => measurable_snd.comp
    ((hMeas c).comp (continuous_markedSlice P₀ L).measurable)),?_⟩
  intro ρ c S x A
  let τ : TotalRepresentation P₀ Z := ⟨(L,ρ.val),ρ.property⟩
  let q := V c (Quot.mk _ τ)
  have hBound : q.1.val = A := by
    funext i
    refine (hLen c τ i).trans ?_
    exact congrFun (inheritedCutLengths_reindex I.symm L.val x c) i
  have hActual : q.1.val ∘ (eT[I,c]) =
      actualMarkedChamberLengths (M c) (hSub[vT[I,c]]) ρ (label[vT[I,c]]) := by
    funext i
    have h' := originalChamberJointCoordinates_lengths J (st c) (eT[I,c]) (M c)
      (hSub[vT[I,c]]) (hN c) (label[vT[I,c]]) (hLabel c) τ ((eT[I,c]) i)
    rwa [Equiv.symm_apply_apply] at h'
  obtain ⟨σ,hσ,he⟩ := original_chamber_joint_representation_readout J (st c) (eT[I,c])
    (M c) (hSub[vT[I,c]]) (hN c) (label[vT[I,c]]) (hLabel c) τ q.1 hActual
  rw [← hBound]
  exact ⟨q.1.nonnegative,σ,hσ,he⟩

end WP.V5.GenuineChildCut
