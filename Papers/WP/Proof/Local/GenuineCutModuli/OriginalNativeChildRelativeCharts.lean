import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildMarkingRelativeRealization
import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedStandardPairs
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberCoordinates

/-! The relative realization applies to the same fixed mixed child
markings supplying the original marked chamber coordinate readout. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "hs₀" => orderedCut_simple l.group κ hs
local notation "hd₀" => orderedCut_disjoint l.group κ hd
local notation "z[" c "]" => GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "hz[" c "]" => lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "C[" c "]" => pieceDomain l.group F (z[c])
local notation "Ω[" c "]" => pieceGroup l.group F (z[c])
local notation "U[" c "]" => cutComponent l.group F (z[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "ce[" c "]" => (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
local notation "be[" c "]" => (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])

/-- An arbitrary marking of the literal stock child used in the original
mixed child coordinate readout has a relative geometric realization on
that same actual native closed child. -/
theorem exists_original_relative_realization_for_reference_chamber_reindex
    (c : Fin (D).components) {g₀ n₀ : ℕ} (st : Stable g₀ n₀)
    (hGenus : (D).genus c = g₀)
    (order : Fin (Fintype.card {j : Fin n // (D).cuspVertex j = c} +
      Fintype.card {j : Fin r × Fin 2 // (D).edgeVertex j = c}) ≃ Fin n₀) :
    let S := W₀.typeData g₀ n₀ st
    let P := reindexPeripheral S.referencePeripheral order
    ∀ (J : CoreMarking S.reference (Γ[c]) P (Q[c]) (B[c]))
      (g : MulAut (Deck S.reference.val)), GeometricMarkingChange P g →
      let j : Deck S.reference.val ≃* Ω[c] := J.equivalence.trans (m[c]).equivalence.symm
      let M : MulAut (Ω[c]) := j.symm.trans (g.trans j)
      (∃ (f : Space (Ω[c]) (C[c]) ≃ₜ Space (Ω[c]) (C[c])) (L : ℍ ≃ₜ ℍ),
          IsotopicToIdentity L ∧ MapsTo L (U[c]) (U[c]) ∧
          (∀ x : Space (Ω[c]) (C[c]), x.val ∈ frontier (imageDomain (Ω[c]) (C[c])) → f x = x) ∧
          (∀ (x : C[c]) (hx : L x.val ∈ C[c]), f (restrictedProjection _ _ x) =
            restrictedProjection _ _ ⟨L x.val,hx⟩) ∧
          ∀ (b : Ω[c]) x, L (b • x) = M b • L x) ∧
      ∀ j : ParabolicCuspClass (Ω[c]), ∃ b : Ω[c],
        M (positiveCuspPrimitive (Ω[c]) j) = b * positiveCuspPrimitive (Ω[c]) j * b⁻¹ := by
  intro S P J g hg
  let j : Deck S.reference.val ≃* Ω[c] := J.equivalence.trans (m[c]).equivalence.symm
  let M : MulAut (Ω[c]) := j.symm.trans (g.trans j)
  let q := classicalLift (Deck S.reference.val) S.reference.val.property.2
  let := classicalLift_discrete (Deck S.reference.val) S.reference.val.property.2
  let := classicalLift_free (Deck S.reference.val) S.reference.val.property.2
  have hArea := actual_reference_native_finite_area S.reference q
  obtain ⟨d,hdPos,hSmall,⟨p⟩⟩ := S.native_reference_standard_pair
  obtain ⟨v⟩ := native_marked_standard_pair l.group κ hi hs hd hf β c
  let a := Fintype.card {j : Fin n // (D).cuspVertex j = c}
  let b := Fintype.card {j : Fin r × Fin 2 // (D).edgeVertex j = c}
  have hCount : n₀ = a+b := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr order).symm
  have hCountNative : (D).boundaryCount c = a+b := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (E[c])).symm
  have hValid : 1 ≤ g₀ ∨ 1 ≤ a+b := by
    unfold Stable at st
    omega
  let p' : PairModel (deepParabolicTruncation q.group d) (coreBoundary q.group d) g₀ (a+b) := hCount ▸ p
  let v' : PairModel (finiteCutCompactCore l.group F (z[c]) (hz[c]))
      (markedCoreBoundary l.group F hs₀ hd₀ (z[c]) (hz[c]) hf) g₀ (a+b) := hGenus ▸ (hCountNative ▸ v)
  have hCore := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  exact exists_original_relative_realization_from_child_marking S.reference q hArea d hdPos hSmall
    l.group F hs₀ hd₀ (z[c]) (hz[c]) hf (Γ[c]) (m[c]) rfl hCore P (Q[c]) (B[c])
    p' v' hValid J g hg

/-- An arbitrary marking of the literal stock child used in the original
mixed child coordinate readout has a relative geometric realization on
that same actual native closed child. -/
theorem exists_original_relative_realization_for_reference_chamber
    (c : Fin (D).components) (st : Stable ((D).genus c) ((D).boundaryCount c)) :
    let S := W₀.typeData ((D).genus c) ((D).boundaryCount c) st
    let P := reindexPeripheral S.referencePeripheral (E[c])
    ∀ (J : CoreMarking S.reference (Γ[c]) P (Q[c]) (B[c]))
      (g : MulAut (Deck S.reference.val)), GeometricMarkingChange P g →
      let j : Deck S.reference.val ≃* Ω[c] := J.equivalence.trans (m[c]).equivalence.symm
      let M : MulAut (Ω[c]) := j.symm.trans (g.trans j)
      (∃ (f : Space (Ω[c]) (C[c]) ≃ₜ Space (Ω[c]) (C[c])) (L : ℍ ≃ₜ ℍ),
          IsotopicToIdentity L ∧ MapsTo L (U[c]) (U[c]) ∧
          (∀ x : Space (Ω[c]) (C[c]), x.val ∈ frontier (imageDomain (Ω[c]) (C[c])) → f x = x) ∧
          (∀ (x : C[c]) (hx : L x.val ∈ C[c]), f (restrictedProjection _ _ x) =
            restrictedProjection _ _ ⟨L x.val,hx⟩) ∧
          ∀ (b : Ω[c]) x, L (b • x) = M b • L x) ∧
      ∀ j : ParabolicCuspClass (Ω[c]), ∃ b : Ω[c],
        M (positiveCuspPrimitive (Ω[c]) j) = b * positiveCuspPrimitive (Ω[c]) j * b⁻¹ := by
  exact exists_original_relative_realization_for_reference_chamber_reindex W₀ R l κ hi hs hd hf P₀ c st rfl (E[c])

end WP.V5.GenuineChildCut
