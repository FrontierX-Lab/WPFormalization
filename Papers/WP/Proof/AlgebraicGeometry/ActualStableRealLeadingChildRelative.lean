import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingIntrinsicKernel
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedRelativeChildKernel

/-! Relative realization on each actual fixed child surface.
This specializes OriginalNativeChildRelativeCharts using the child's own pants. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "hs₀" => orderedCut_simple l.group κ hs
local notation "hd₀" => orderedCut_disjoint l.group κ hd
local notation "z[" c "]" => GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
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

theorem child_relative
    (c : Fin (D).components) (Z : Fixed)
    (hGenus : (D).genus c = Z.g)
    (order : Fin (Fintype.card {j : Fin n // (D).cuspVertex j = c} +
      Fintype.card {j : Fin r × Fin 2 // (D).edgeVertex j = c}) ≃ Fin Z.n) :
    let P := reindexPeripheral Z.P order
    ∀ (J : CoreMarking Z.Source (Γ[c]) P (Q[c]) (B[c]))
      (g : MulAut (Deck Z.Source.val)), GeometricMarkingChange P g →
      let j : Deck Z.Source.val ≃* Ω[c] := J.equivalence.trans (m[c]).equivalence.symm
      let M : MulAut (Ω[c]) := j.symm.trans (g.trans j)
      (∃ (f : Space (Ω[c]) (C[c]) ≃ₜ Space (Ω[c]) (C[c])) (L : ℍ ≃ₜ ℍ),
          IsotopicToIdentity L ∧ MapsTo L (U[c]) (U[c]) ∧
          (∀ x : Space (Ω[c]) (C[c]), x.val ∈ frontier (imageDomain (Ω[c]) (C[c])) → f x = x) ∧
          (∀ (x : C[c]) (hx : L x.val ∈ C[c]), f (restrictedProjection _ _ x) =
            restrictedProjection _ _ ⟨L x.val,hx⟩) ∧
          ∀ (b : Ω[c]) x, L (b • x) = M b • L x) ∧
      ∀ j : ParabolicCuspClass (Ω[c]), ∃ b : Ω[c],
        M (positiveCuspPrimitive (Ω[c]) j) = b * positiveCuspPrimitive (Ω[c]) j * b⁻¹ := by
  intro P J g hg
  let j : Deck Z.Source.val ≃* Ω[c] := J.equivalence.trans (m[c]).equivalence.symm
  let M : MulAut (Ω[c]) := j.symm.trans (g.trans j)
  let q := classicalLift (Deck Z.Source.val) Z.Source.val.property.2
  let := classicalLift_discrete (Deck Z.Source.val) Z.Source.val.property.2
  let := classicalLift_free (Deck Z.Source.val) Z.Source.val.property.2
  have hArea := actual_reference_native_finite_area Z.Source q
  obtain ⟨d,hdPos,hSmall,⟨p⟩⟩ := native_reference_standard_pair_of_pants
    (actualWPPants Z.g Z.n Z.hs)
  obtain ⟨v⟩ := native_marked_standard_pair l.group κ hi hs hd hf β c
  let a := Fintype.card {j : Fin n // (D).cuspVertex j = c}
  let b := Fintype.card {j : Fin r × Fin 2 // (D).edgeVertex j = c}
  have hCount : Z.n = a+b := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr order).symm
  have hCountNative : (D).boundaryCount c = a+b := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (E[c])).symm
  have hValid : 1 ≤ Z.g ∨ 1 ≤ a+b := by
    have st := Z.hs
    unfold Stable at st
    omega
  let p' : PairModel (deepParabolicTruncation q.group d) (coreBoundary q.group d) Z.g (a+b) :=
    hCount ▸ p
  let v' : PairModel (finiteCutCompactCore l.group F (z[c]) (hz[c]))
      (markedCoreBoundary l.group F hs₀ hd₀ (z[c]) (hz[c]) hf) Z.g (a+b) :=
    hGenus ▸ (hCountNative ▸ v)
  have hCore := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  exact exists_original_relative_realization_from_child_marking Z.Source q hArea d hdPos hSmall
    l.group F hs₀ hd₀ (z[c]) (hz[c]) hf (Γ[c]) (m[c]) rfl hCore P (Q[c]) (B[c])
    p' v' hValid J g hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
