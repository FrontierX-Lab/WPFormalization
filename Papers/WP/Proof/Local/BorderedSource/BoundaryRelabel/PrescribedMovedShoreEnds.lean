import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeMarkedShoreLabels

/-! Prescribe the exact exterior end that moves across each true original
shore and retain the complementary exterior label. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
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

private theorem remaining_of_three_marked_ends {T : Type*} [Fintype T]
    (hT : Fintype.card T = 3) (x y : T) (hxy : x ≠ y) :
    ∃ z : T, z ≠ x ∧ z ≠ y ∧ ∀ t, t = x ∨ t = y ∨ t = z := by
  classical
  let S := ((Finset.univ : Finset T).erase x).erase y
  have hy : y ∈ (Finset.univ : Finset T).erase x := Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ _⟩
  have hx : x ∈ (Finset.univ : Finset T) := Finset.mem_univ _
  have hC : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx,Finset.card_univ,hT]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hC
  have hzMem : z ∈ S := by rw [hz]; exact Finset.mem_singleton_self _
  have hzY : z ≠ y := (Finset.mem_erase.mp hzMem).1
  have hzX : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hzMem).2).1
  refine ⟨z,hzX,hzY,fun t => ?_⟩
  by_cases htX : t = x
  · exact Or.inl htX
  by_cases htY : t = y
  · exact Or.inr (Or.inl htY)
  have ht : t ∈ S := Finset.mem_erase.mpr ⟨htY,Finset.mem_erase.mpr ⟨htX,Finset.mem_univ _⟩⟩
  rw [hz] at ht
  exact Or.inr (Or.inr (Finset.mem_singleton.mp ht))

/-- Given the actual specified end to cross the old cuff, its opposite
marked disk point is chosen uniquely from the remaining exterior slot. -/
theorem actual_pants_shore_chart_with_prescribed_moved_end
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (b : Fin 2) (moved : M (e,b)) (hm : moved ≠ Sum.inl (cutCuff (e,b))) :
    ∃ (E : (shore (e,b)) ≃ₜ TwicePuncturedDisk) (kept : M (e,b)),
      kept ≠ moved ∧ kept ≠ Sum.inl (cutCuff (e,b)) ∧
      (∀ t : M (e,b), t = Sum.inl (cutCuff (e,b)) ∨ t = moved ∨ t = kept) ∧
      (∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e b kept moved E := by
  classical
  let L := nativeMarkedShoreLabels Δ κ hi hs hd hf β (e,b)
  let S := (D).Boundary ((D).edgeVertex (e,b))
  let : Fintype (M (e,b)) := Fintype.ofEquiv S L.symm
  have hC : Fintype.card (M (e,b)) = 3 :=
    (Fintype.card_congr L).trans (hPants ((D).edgeVertex (e,b))).2
  obtain ⟨kept,hK₀,hKm,hThree⟩ := remaining_of_three_marked_ends hC
    (Sum.inl (cutCuff (e,b))) moved hm.symm
  obtain ⟨E,negative,hNK,hN₀,hE,hRead⟩ := actual_ordered_pants_shore_chart_with_chosen_end_limits
    Δ κ hi hs hd hf β ι e hOmit hNe hPants b kept hK₀
  have hn : negative = moved := ((hThree negative).resolve_left hN₀).resolve_right hNK
  exact ⟨E,kept,hKm,hK₀,hThree,hE,hn ▸ hRead⟩

#print axioms actual_pants_shore_chart_with_prescribed_moved_end

end WP.V5.BoundaryRelabelProposal
