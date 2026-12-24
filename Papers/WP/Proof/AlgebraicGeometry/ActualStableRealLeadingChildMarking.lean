import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChildRelative

/-! The reference surface of each fixed child admits an actual labelled chamber marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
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


def childOrder (c : Fin (D).components) (Z : Fixed)
    (e : Fin ((D).boundaryCount c) ≃ Fin Z.n) := (E[c]).trans e

abbrev ChildMarking (c : Fin (D).components) (Z : Fixed)
    (e : Fin ((D).boundaryCount c) ≃ Fin Z.n) :=
  CoreMarking Z.Source (Γ[c]) (reindexPeripheral Z.P ((E[c]).trans e)) (Q[c]) (B[c])

theorem child_marking (c : Fin (D).components) (Z : Fixed) (hg : (D).genus c = Z.g)
    (e : Fin ((D).boundaryCount c) ≃ Fin Z.n) :
    Nonempty (ChildMarking R l κ hi hs hd hf P₀ c Z e) := by
  let q := (E[c]).trans e
  let hC := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  exact WP.V5.Local.MarkedReference.Classical.fixed_reference_marking (Γ[c]) (m[c])
    l.group hf F hs₀ hd₀ (z[c]) (hz[c]) rfl hC (Q[c]) (B[c]) Z.Source
    (reindexPeripheral Z.P q) (reindexReferencePants Z.P q (actualWPPants Z.g Z.n Z.hs)) hg

omit [DiscreteTopology l.group] in
include hs hd in
theorem oriented_transport (M : GeometricMarkingGroup P₀) (i₀ : Fin r)
    (k : referenceOrderedOrientedStabilizer M (nativeReferencePSLAxis R.val l ∘ κ))
    (f : M.geometricAut) (hClass : mappingClassOf P₀ M f = k.val.val) :
    Nonempty (OriginalOrientedBasedCutTransport R (nativeReferencePSLAxis R.val l ∘ κ) f.val) := by
  let _ := M.inner_normal
  apply OriginalOrientedBasedCutTransport.exists_of_geometric P₀
    (nativeReferencePSLAxes_simple R.val l κ hs hd) i₀ R.property.2 f.val
      ((M.geometric_mem _).mp f.property)
  intro i
  let a := nativeReferencePSLAxis R.val l (κ i)
  have h : mappingClassOf P₀ M f • ConjClasses.mk a.deck = ConjClasses.mk a.deck := by
    rw [hClass]
    exact congrFun k.property i
  rw [markingClassOf_conjClass] at h
  obtain ⟨d,hConj⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
  exact ⟨d,hConj.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
