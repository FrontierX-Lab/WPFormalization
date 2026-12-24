import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualTwoEdgeCutFrontier
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.PeriodicGeodesicSpines
import Papers.WP.Proof.Geometry.ActualCarrierTwoPeriodicLines
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCollaredNeighborhood

/-! Two original simple axial traces that meet at exactly one point form a
literal two-edge spine. Its narrow collar avoids every retained cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.GeodesicNeighborhood WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CyclicFaces
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.SourceLoops WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.StrongTrace

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]

local notation "π" => OrbitSurface.projection Γ
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

/-- A single-crossing pair in a higher-Euler original cut component has a
compact frontier whose primitive geodesic class is a new original cuff. -/
theorem exists_actual_crossed_rose_new_frontier
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (hs : ∀ c ∈ F,
      InjOn (π ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (hEuler : 2 ≤ (OriginalBD.borderedGeometry Γ F z hz hFinite hs hd).negativeEuler)
    (g h : Γ) (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (ha₀ : a 0 = z) (hb₀ : b 0 = z)
    (hg : ∀ s, g • a s = a (s + L)) (hh : ∀ s, h • b s = b (s + M))
    (haSimple : InjOn (π ∘ a) (Ico 0 L)) (hbSimple : InjOn (π ∘ b) (Ico 0 M))
    (hNe : range a ≠ range b)
    (hOne : (range (π ∘ a) ∩ range (π ∘ b)).Subsingleton)
    (haAway : range (π ∘ a) ⊆ (cutTrace Γ F)ᶜ)
    (hbAway : range (π ∘ b) ⊆ (cutTrace Γ F)ᶜ) :
    let B := completeBorderedGeometry Γ hFinite
    let l := completeBorderedGeometry_originalMatrixLift Γ hFinite
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (c : B.curves.Primitive),
      N.support = range (π ∘ a) ∪ range (π ∘ b) ∧ D.region ⊆ (cutTrace Γ F)ᶜ ∧
      c ∈ essentialGeodesics B N D CY rfl (sourceLoopStraightening B rfl l) ∧
      primitiveEquiv B.surface rfl B.curves l c ∉ F := by
  intro B l
  let f : Fin 2 → ℝ → ℍ := Fin.cases a (fun _ => b)
  let len : Fin 2 → ℝ := Fin.cases L (fun _ => M)
  have hf (i : Fin 2) : Isometry (f i) := by fin_cases i <;> assumption
  have hLen (i : Fin 2) : 0 < len i := by fin_cases i <;> assumption
  have hStart (i : Fin 2) : π (f i 0) = π z := by
    fin_cases i
    · exact congrArg π ha₀
    · exact congrArg π hb₀
  have haPer : Function.Periodic (π ∘ a) L := fun t => by
    change π (a (t+L)) = π (a t)
    rw [← hg,OrbitSurface.projection_smul]
  have hbPer : Function.Periodic (π ∘ b) M := fun t => by
    change π (b (t+M)) = π (b t)
    rw [← hh,OrbitSurface.projection_smul]
  have hPer (i : Fin 2) : Function.Periodic (π ∘ f i) (len i) := by fin_cases i <;> assumption
  have hSimple (i : Fin 2) : InjOn (π ∘ f i) (Ico 0 (len i)) := by fin_cases i <;> assumption
  have hCross (i j : Fin 2) (hij : i ≠ j) :
      (range (π ∘ f i) ∩ range (π ∘ f j)).Subsingleton := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hOne
    · change (range (π ∘ b) ∩ range (π ∘ a)).Subsingleton
      rwa [inter_comm]
    · exact (hij rfl).elim
  let N := actual_common_base_simple_geodesic_spine Γ (Fin 2) (π z)
    f hf len hLen hStart hPer hSimple hCross
  obtain ⟨hGeod,hSupport⟩ := actual_common_base_simple_geodesic_spine_readout Γ (Fin 2) (π z)
    f hf len hLen hStart hPer hSimple hCross
  have hN : N.support = range (π ∘ a) ∪ range (π ∘ b) := by
    rw [hSupport]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨0,hx⟩
      · exact mem_iUnion.mpr ⟨1,hx⟩
  have haMem : π z ∈ range (π ∘ a) := ⟨0,congrArg π ha₀⟩
  have hbMem : π z ∈ range (π ∘ b) := ⟨0,congrArg π hb₀⟩
  have hzN : π z ∈ N.support := hN.symm ▸ Or.inl haMem
  have hConn : IsPreconnected N.support := by
    rw [hN]
    exact IsPreconnected.union (π z) haMem hbMem
      (isPreconnected_range ((OrbitSurface.continuous_projection Γ).comp ha.continuous))
      (isPreconnected_range ((OrbitSurface.continuous_projection Γ).comp hb.continuous))
  have hNC : ¬ IsCyclic (subregionDeckGroup Γ N.support z hzN) := by
    have haN : π '' range a ⊆ N.support := by rw [← range_comp,hN]; exact subset_union_left
    have hbN : π '' range b ⊆ N.support := by rw [← range_comp,hN]; exact subset_union_right
    have haJoin : JoinedIn (π ⁻¹' N.support) z (a 0) := by rw [ha₀]; exact JoinedIn.refl hzN
    have hbJoin : JoinedIn (π ⁻¹' N.support) z (b 0) := by rw [hb₀]; exact JoinedIn.refl hzN
    exact subregionDeckGroup_not_isCyclic_of_two_periodic_lines Γ N.support z hzN g h a b
      ha hb L M 0 0 hL hM hg hh haN hbN haJoin hbJoin hNe
  let U := (cutTrace Γ F)ᶜ
  have hOpen : IsOpen U := (cutTrace_compact Γ F).isClosed.isOpen_compl
  have hU : N.support ⊆ U := by rw [hN]; exact union_subset haAway hbAway
  obtain ⟨D,hD,hColl⟩ :=
    actual_geodesic_collared_small_regular_neighborhood Γ N hGeod U hOpen hU
  have hEdges : Nat.card N.Edge ≤ 2 := by
    change Nat.card (Fin 2) ≤ 2
    simp
  obtain ⟨c,hc,hNew⟩ := exists_actual_new_frontier_of_two_edge_spine Γ hFinite F z hz hs hd
    hEuler N D hConn hColl hEdges hD hzN hNC
  exact ⟨N,D,c,hN,hD,hc,hNew⟩

end WP.Geometry.HyperbolicModel.FiniteCut
