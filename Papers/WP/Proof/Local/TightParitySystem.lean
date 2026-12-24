import Papers.WP.Proof.Tight.JointCuspRecover
import Papers.WP.Proof.Local.TightParityGluing

/-! Parity characters in the native chart for a connected complement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut.TightParity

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

open MulAction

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
    (h : CuspChamber.Identified W R l P κ hi hs hd hf ι D st j)
    (hD : D.components ≤ 1) : Dual P axes := by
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
  have hu (i j) (d : Deck Γ) (_ : d • B i = B j) : i = j :=
    Fin.ext (by have h₁ := i.isLt; have h₂ := j.isLt; omega)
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
  apply glue P _ _ _ _ _ B ho hu hSimple J hj hD ht
  intro t i d x hx
  obtain ⟨N, hN⟩ := hA t
  exact CuspRecover.peripheral P axes D t (S t).referencePeripheral (j t) hSimple (ht t) _ N _ hN
    i d x hx

end Tracking
end WP.V5.GenuineChildCut.TightParity
end
