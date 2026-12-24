import Papers.WP.Proof.Local.DisjointCarriers.ReferencePlacedNativeReadout
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceNativePieceWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsNamedAxisRetwist

/-! The named actual arclength axes and common reference words extracted
from the original placed closed chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.Axial PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

variable {F : ReferencePantsGraphFrames D x Pᵥ ρ τ} {q : Fin D.components → PSL2}
  {Γ : SurfaceGroup} {l : SL2Lift (Deck Γ)} [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {cut : Fin r → PSLAxis Γ}
  {hs : ∀ i : Fin r, InjOn (OrbitSurface.projection l.group ∘
    (Classes.representative l.group (prescribedNativeTuple Γ l cut i)).axis)
    (Ico 0 (Classes.length l.group (prescribedNativeTuple Γ l cut i)))}
  {hd : ∀ i j : Fin r, i ≠ j → Disjoint (Classes.trace l.group (prescribedNativeTuple Γ l cut i))
    (Classes.trace l.group (prescribedNativeTuple Γ l cut j))}
  {hf : OrbitSurface.area l.group univ ≠ ⊤} {β : Fin n ≃ ParabolicCuspClass l.group}
  {c : Fin D.components} {z : ℍ}

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ
local notation "Ω" => pieceGroup l.group K z
local notation "C" => pieceDomain l.group K z
local notation "R" => Rᵥ c
local notation "SideIx" => {s : Fin r × Fin 2 // D.edgeVertex s = c}
local notation "CuspIx" => {j : Fin n // D.cuspVertex j = c}
local notation "p" i:max => (Pᵥ c).generator i

variable {hz : z ∈ FiniteCut.cutOpen l.group (orderedCut l.group (prescribedNativeTuple Γ l cut))}
  (Q : ReferencePlacedNativeReadout F q Γ l cut hs hd hf β c z hz)

/-- The original real seam frame on the actual named native lift. -/
def prescribed_readout_axis (s : SideIx) (t : ℝ) : C :=
  ⟨q c • conjugateAxis (F.frame s.val.1 s.val.2) t, by
    have h : q c • conjugateAxis (F.frame s.val.1 s.val.2) t ∈ F.placedAxis q s.val := by
      obtain ⟨⟨i,j⟩,rfl⟩ := s
      exact ⟨_,mem_range_self t,rfl⟩
    rw [← Q.sideAxis_spec s,← cutLiftAxis_range] at h
    obtain ⟨u,hu⟩ := h
    rw [← hu]
    exact (namedPantsPhysicalAxis l.group K z (Q.sideLift s) u).property⟩

/-- The named physical frame uses the original arclength, including at
all lifts on its own closed core. -/
theorem prescribed_readout_axis_isometry (s : SideIx) : Isometry (prescribed_readout_axis Q s) :=
  (isometry_smul ℍ (q c)).comp (isometry_conjugateAxis (F.frame s.val.1 s.val.2))

/-- Both real frames cover the same complete original named axis. -/
theorem prescribed_readout_axis_range (s : SideIx) :
    range (prescribed_readout_axis Q s) =
      range (namedPantsPhysicalAxis l.group K z (Q.sideLift s)) := by
  apply (Subtype.val_injective : Injective (Subtype.val : C → ℍ)).image_injective
  rw [← range_comp,← range_comp]
  change range (fun t : ℝ => q c • conjugateAxis (F.frame s.val.1 s.val.2) t) =
    range (cutLiftAxis l.group (Q.sideLift s).val.1.val (Q.sideLift s).val.2)
  rw [cutLiftAxis_range,Q.sideAxis_spec,placedAxis,← range_comp]
  obtain ⟨⟨i,j⟩,rfl⟩ := s
  rfl

/-- The original labelled based reference word on this physical or cusp
end, read through its exact native end equivalence. -/
def prescribed_readout_word (j : markedIndex l.group K z) : Deck (R).val :=
  j.elim (fun b => let s := Q.sideBoundary.symm b
    p (s.property ▸ prescribedCuffSlot D s.val.1 s.val.2))
    (fun p₀ => let j := Q.cusp.symm p₀
      p (j.property ▸ prescribedCuspSlot D j.val))

/-- Physical readout words realize the positive native arclength step on
this very closed lift with the original orientation sign. -/
theorem prescribed_readout_physical_step (hFrame : ∀ i j, prescribedReferenceCuffDeck D x Pᵥ ρ i j ^
    F.sign i j = physicalAxisTranslation (F.frame i j) (x.val i)) (s : SideIx) (t : ℝ) :
    let a := p (s.property ▸ prescribedCuffSlot D s.val.1 s.val.2)
    (Q.deck a ^ F.sign s.val.1 s.val.2) • (prescribed_readout_axis Q s t).val =
      (prescribed_readout_axis Q s (t + x.val s.val.1)).val :=
  prescribed_native_physical_piece_word_translates F q Γ l cut c z Q.deck Q.deck_project hFrame s t

/-- The named reference words are the original marked native primitives
up to signed conjugacy, on both types of actual ends. -/
theorem prescribed_readout_word_signed_primitive
    (hLen : ∀ i, (cut i).period = x.val i)
    (hFrame : ∀ i j, prescribedReferenceCuffDeck D x Pᵥ ρ i j ^ F.sign i j =
      physicalAxisTranslation (F.frame i j) (x.val i))
    (P : PeripheralSystem Γ n) (hβ : β = peripheralCuspClassEquiv Γ l P)
    (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j)
    (j : markedIndex l.group K z) :
    let a := Q.deck (prescribed_readout_word Q j)
    let b := markedEndDeck l.group K (orderedCut_simple l.group κ hs)
      (orderedCut_disjoint l.group κ hd) z hz j
    ∃ d : Ω, a = d * b * d⁻¹ ∨ a = d * b⁻¹ * d⁻¹ := by
  cases j with
  | inl k =>
    let s := Q.sideBoundary.symm k
    have hB : boundaryCutLiftComponent l.group K z (Q.sideLift s) = k :=
      (Q.sideBoundary_spec s).symm.trans (Q.sideBoundary.apply_symm_apply k)
    simpa only [prescribed_readout_word,Sum.elim_inl,hB] using
      prescribed_native_physical_piece_word F q Γ l cut c z hz
      (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
      Q.deck Q.deck_project hLen hFrame s (Q.sideLift s) (Q.sideAxis_spec s) (Q.sideClass_spec s)
  | inr k =>
    let j := Q.cusp.symm k
    have hLabel :
        finiteCutCuspClassMap l.group K z hz k = peripheralCuspClassEquiv Γ l P j.val := by
      have hK : Q.cusp j = k := Q.cusp.apply_symm_apply k
      calc
        _ = β j.val :=
          (congrArg (finiteCutCuspClassMap l.group K z hz) hK.symm).trans (Q.cusp_spec j)
        _ = _ := congrArg (fun b : Fin n ≃ ParabolicCuspClass l.group => b j.val) hβ
    simpa only [prescribed_readout_word,Sum.elim_inr,markedEndDeck] using
      prescribed_native_cusp_piece_word q Γ l cut c z hz Q.deck Q.deck_project P hP j k hLabel

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
