import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeNestedVertexLabelling
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberHalfWall
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberRegion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedCutPeripheralVertex

/-! The exact physical sign of a retained coarse end places its labelled
stock cusp at the corresponding original fine half-side. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (ι : Fin k ↪ Fin r)

local notation "Γ" => R.val
local notation "B" => nativeReferencePSLAxis Γ l ∘ κ
local notation "A" => nativeReferencePSLAxis Γ l ∘ (κ ∘ ι)
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "E" => orderedCut l.group (κ ∘ ι)
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "V" c:max => originalNativeRegluingChamber R l P (κ ∘ ι) gi gs gd hf c
local notation "N" => originalNativeNumberedDownstairsVertex R l P κ hi hs hd hf
local notation "z₀" c:max => FiniteCut.GlobalFactory.lift l.group E
  ((componentEquiv l.group (κ ∘ ι) gi gs gd hf β).symm c)

variable (i : Fin k) (s : Fin 2)

local notation "c" => (Q).edgeVertex (i,s)
local notation "S" => componentSurface Γ A (V c)
local notation "C" => componentRegion Γ A (V c)
local notation "d" => OppositeRegluing.sideDeck l.group (κ ∘ ι) gi gs gd hf β i s

/-- A matching actual fine chamber fixed by the framed retained word
has the native incidence of its actual original coarse sign. -/
theorem original_nested_native_retained_half_side {q : ℕ} (b : Fin q → PSLAxis S)
    (u : Vertex S b) (w : Vertex Γ B)
    (hRegion : componentRegion Γ B w = C ∩ componentRegion S b u)
    (hDeck : Deck (componentSurface Γ B w) = Deck (componentSurface S b u))
    (p : Deck S) (hp : componentAction S b p u = u)
    (hWord : (p : PSL2) = ((l.equivalence d * (B (ι i)).deck * (l.equivalence d)⁻¹ : Deck Γ) : PSL2)) :
    N (downstairsComponent Γ B w) = (D).edgeVertex (ι i,s) := by
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ B w
  have hzC : z ∈ C := (hRegion ▸ hz).1
  have hC := original_native_regluing_chamber_region R l P (κ ∘ ι) gi gs gd hf c
  have hZ₀ : z₀ c ∈ FiniteCut.cutOpen l.group E := lift_mem l.group E _
  have hZC : z ∈ cutComponent l.group E (z₀ c) := hC ▸ hzC
  have hFOpen : FiniteCut.cutOpen l.group F = CutTree.cutOpen Γ B := by
    have hEq := prescribedNativeTuple_cutOpen Γ l B
    rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ] at hEq
    exact hEq
  have hZ : z ∈ FiniteCut.cutOpen l.group F := hFOpen.symm ▸ hz.1
  have hWall := original_nested_retained_wall_incident A (V c) b B u w hDeck p hp (ι i)
    (l.equivalence d) (Subtype.ext hWord)
  have hAxis : (orderedLiftedWall Γ B (ι i) (l.equivalence d)).val = axisLift l.group (κ (ι i)) d :=
    (nativeReferencePSLAxis_lift_frame Γ l (κ (ι i)) d).1.trans (axisLift_eq_normalized l.group (κ (ι i)) d).symm
  have hComp : componentRegion Γ B w = cutComponent l.group F z := by
    rw [componentRegion_eq_componentIn Γ B w ⟨z,hz.1⟩ hz.2]
    unfold FiniteCut.cutComponent
    rw [hFOpen]
  have hDomain : frontier (pieceDomain l.group F z) = frontier (componentRegion Γ B w) := by
    rw [frontier,frontier,(pieceDomain_closed l.group F z).closure_eq,
      pieceDomain_interior_eq_component l.group F z hZ,(componentRegion_isOpen Γ B w).interior_eq,
      pieceDomain,hComp]
  have hWall' : axisLift l.group (κ (ι i)) d ⊆ frontier (pieceDomain l.group F z) := by
    rw [←hAxis,hDomain]
    exact hWall
  have hSign := cutLiftSide_eq_in_chamber l.group E (z₀ c) hZ₀ (κ (ι i))
    (orderedCutEquiv l.group (κ ∘ ι) gi i).property d z hZC
  have hFrame : cutLiftSide l.group (z₀ c) (κ (ι i)) d = finTwoEquiv s :=
    original_reference_retained_halfwall_sign R l (κ ∘ ι) gi gs gd hf β i s
  have hSign' := hFrame.symm.trans hSign
  have hV := original_sideVertex_of_lift l.group κ hi hs hd (ι i) d z hZ hWall'
  rw [←hSign',Equiv.symm_apply_apply] at hV
  rw [originalNativeNumberedDownstairsVertex_at_point R l P κ hi hs hd hf w z hz hZ,←hV]
  rfl

end WP.V5.GenuineChildCut
