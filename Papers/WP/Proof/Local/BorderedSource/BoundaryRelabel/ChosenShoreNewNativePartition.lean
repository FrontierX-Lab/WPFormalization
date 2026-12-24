import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShoreNativeSlotReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShoreJordanNeighborhoods
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalJordanPartitionVertices

/-! The exact four exterior end labels of the actual replacement
partition read their native new fine vertices. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster WP.V5.Local
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn WP.Topology.CanonicalOrientableBoundary WP.Topology.RetainedPantsChart

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "Slabel" => markedSideEquiv Δ κ hi hs hd
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "V" j:max => sideVertex Δ κ hi hs hd j
local notation "zAt" j:max => lift Δ F (V j)
local notation "hzAt" j:max => lift_mem Δ F (V j)
local notation "child" j:max => (Slabel).symm j
local notation "cutCuff" j:max => (child j).2
local notation "vAt" j:max => (D).edgeVertex j
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "Ω" j:max => ambientComponentImage Δ F (zAt j)
local notation "shore" j:max => (Subtype.val ⁻¹' closure (Ω j) : Set (W (j).1))

local notation "M" j:max => markedIndex Δ F (zAt j)
local notation "ReadAt" e:max b:max F':max hS':max hD':max k:max d:max =>
  OriginalShoreEndReadsVertex Δ F (zAt (e,b)) (hzAt (e,b)) hS hD F' hS' hD' k d

private theorem actual_chosen_open_neighborhoods_read_shore_vertices
    (e : Fin r) (b : Fin 2)
    (positive negative : M (e,b))
    (E : (shore (e,b)) ≃ₜ TwicePuncturedDisk)
    (hE : orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e b positive negative E)
    (F' : Finset (Classes.Primitive Δ))
    (hS' : ∀ c ∈ F', InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hD' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (u v : Components Δ F') (U O : Set ℂ) (hU : IsOpen U) (hV : IsOpen O)
    (hp : (1/2 : ℂ) ∈ U) (hn : -(1/2 : ℂ) ∈ O)
    (hRegionP : ∀ p : (shore (e,b)), (E p).val ∈ U → p.val.val ∈ componentImage Δ F' u)
    (hRegionN : ∀ p : (shore (e,b)), (E p).val ∈ O → p.val.val ∈ componentImage Δ F' v) :
    ReadAt e b F' hS' hD' positive u ∧ ReadAt e b F' hS' hD' negative v := by
  obtain ⟨J,f,P,hJ,hF,hPlus,hMinus,hFixed,hTail⟩ := hE
  let X : Set (OrbitSurface Δ) := range (fun p : (shore (e,b)) => p.val.val)
  let i : (shore (e,b)) → X := fun p => ⟨p.val.val,mem_range_self p⟩
  have hI : Bijective i := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun p : X => p.val) h
    · rintro ⟨a,⟨p,rfl⟩⟩
      exact ⟨p,rfl⟩
  let iE := Equiv.ofBijective i hI
  let j := iE ∘ J
  let diskRead := E ∘ iE.symm
  have hj (p : actualRetainedPantsSet Δ F (zAt (e,b)) (cutCuff (e,b))) :
      (j p).val = closedPieceAmbientMap Δ F (zAt (e,b)) p.val := hJ p
  have hRead (p : actualRetainedPantsSet Δ F (zAt (e,b)) (cutCuff (e,b))) : (diskRead (j p)).val = f (P p.val).val := by
    change (E (iE.symm (iE (J p)))).val = _
    rw [iE.symm_apply_apply,hF]
  have hLift {S : Set ℂ} {d : Components Δ F'}
      (h : ∀ p : (shore (e,b)), (E p).val ∈ S → p.val.val ∈ componentImage Δ F' d) :
      ∀ p : X, (diskRead p).val ∈ S → p.val ∈ componentImage Δ F' d := by
    intro p
    obtain ⟨x,rfl⟩ := iE.surjective p
    change (E (iE.symm (iE x))).val ∈ S → _
    rw [iE.symm_apply_apply]
    exact h x
  have hpMark : f (markedCircleMap Δ F hS hD (zAt (e,b)) (hzAt (e,b)) hf ⟨positive,0⟩) ∈ U := by
    rw [(hPlus _).mpr (mem_range_self 0)]
    exact hp
  have hnMark : f (markedCircleMap Δ F hS hD (zAt (e,b)) (hzAt (e,b)) hf ⟨negative,0⟩) ∈ O := by
    rw [(hMinus _).mpr (mem_range_self 0)]
    exact hn
  exact ⟨original_marked_shore_end_reads_new_native_vertex Δ F (zAt (e,b)) (hzAt (e,b)) hf hS hD
      _ j diskRead hj f P hRead hFixed hTail F' hS' hD' positive u U hU hpMark (hLift hRegionP),
    original_marked_shore_end_reads_new_native_vertex Δ F (zAt (e,b)) (hzAt (e,b)) hf hS hD
      _ j diskRead hj f P hRead hFixed hTail F' hS' hD' negative v O hV hnMark (hLift hRegionN)⟩

/-- In the original opened chamber, both exact exterior marked labels
of each physical shore read the new native inside or outside vertex. -/
theorem actual_chosen_four_ended_partition_reads_new_end_vertices
    (e : Fin r) (A : (W e) ≃ₜ fourEndedUnitPlane)
    (E₀ : (shore (e,0)) ≃ₜ TwicePuncturedDisk) (E₁ : (shore (e,1)) ≃ₜ TwicePuncturedDisk)
    (J₀ J₁ E : ℂ ≃ₜ ℂ)
    (p₀ n₀ : M (e,0)) (p₁ n₁ : M (e,1))
    (hRead₀ : orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e 0 p₀ n₀ E₀)
    (hRead₁ : orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e 1 p₁ n₁ E₁)
    (hI₀ : J₀ (1/2) = 2/3) (hI₁ : J₀ (-(1/2)) = -2/3)
    (hO₀ : J₁ (1/2) = 0) (hO₁ : J₁ (-(1/2)) = 1/2)
    (hS₀ : ∀ p : (shore (e,0)), (A p.val).val = J₀ (E₀ p).val)
    (hS₁ : ∀ p : (shore (e,1)), (A p.val).val = (‖J₁ (E₁ p).val‖⁻¹)^2 • J₁ (E₁ p).val)
    (h₀ : ‖E.symm 0‖ < 1) (h₁ : ‖E.symm 1‖ < 1) (hN : 1 < ‖E.symm (-1)‖)
    (F' : Finset (Classes.Primitive Δ))
    (hS' : ∀ c ∈ F', InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hD' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (T : Set (OrbitSurface Δ))
    (hTrace : ∀ p : W e, p.val ∈ T ↔ ‖E.symm (unitFourPuncturePlaneHomeomorph (A p)).val‖ = 1)
    (u v : Components Δ F') (huv : u ≠ v)
    (hParts : W e \ T = componentImage Δ F' u ∪ componentImage Δ F' v) :
    ∃ i o : Components Δ F', ((i = u ∧ o = v) ∨ (i = v ∧ o = u)) ∧
      ReadAt e 0 F' hS' hD' p₀ i ∧ ReadAt e 0 F' hS' hD' n₀ o ∧
      ReadAt e 1 F' hS' hD' p₁ o ∧ ReadAt e 1 F' hS' hD' n₁ i := by
  let B := A.trans unitFourPuncturePlaneHomeomorph
  obtain ⟨i,o,_,hInside,hOutside,hIO⟩ := original_marked_jordan_faces_are_two_actual_vertices Δ F'
    B E hTrace u v huv hParts
  obtain ⟨⟨U₀p,hU₀p,h₀p,hMap₀p⟩,⟨U₀n,hU₀n,h₀n,hMap₀n⟩,⟨U₁n,hU₁n,h₁n,hMap₁n⟩,
    ⟨U₁p,hU₁p,h₁p,hMap₁p⟩⟩ := four_ended_marked_shore_neighborhoods_of_jordan_partition
      E J₀ J₁ h₀ h₁ hN hI₀ hI₁ hO₀ hO₁
  have hPlanar (p : W e) : (B p).val = leftCircleCoordinates (A p).val := rfl
  obtain ⟨hP₀,hN₀⟩ := actual_chosen_open_neighborhoods_read_shore_vertices Δ κ hi hs hd hf β ι
    e 0 p₀ n₀ E₀ hRead₀ F' hS' hD' i o U₀p U₀n hU₀p hU₀n h₀p h₀n
    (fun p hp => hInside p.val (by rw [hPlanar,hS₀]; exact hMap₀p _ hp))
    (fun p hp => hOutside p.val (by rw [hPlanar,hS₀]; exact hMap₀n _ hp))
  obtain ⟨hP₁,hN₁⟩ := actual_chosen_open_neighborhoods_read_shore_vertices Δ κ hi hs hd hf β ι
    e 1 p₁ n₁ E₁ hRead₁ F' hS' hD' o i U₁p U₁n hU₁p hU₁n h₁p h₁n
    (fun p hp => hOutside p.val (by rw [hPlanar,hS₁]; exact hMap₁p _ hp (E₁ p).property.2.1))
    (fun p hp => hInside p.val (by rw [hPlanar,hS₁]; exact hMap₁n _ hp))
  exact ⟨i,o,hIO,hP₀,hN₀,hP₁,hN₁⟩

#print axioms actual_chosen_four_ended_partition_reads_new_end_vertices

end WP.V5.BoundaryRelabelProposal
