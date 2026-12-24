import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalAxesAnchor
import Papers.WP.Proof.Local.T0.PSLCyclicCentralizer
import Papers.WP.Proof.Geometry.CoherentSL.Restriction

/-! A fixed compact generator anchor and the positive-area original hull
needed together for the anchored isoperimetric inequality (X.6). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "π" => OrbitSurface.projection l.group
local notation "A" => OrbitSurface.area l.group

/-- For each original basepoint, choose a compact connected set of original
based loops whose hull has positive area. Every original domain carrying
those loops has noncyclic monodromy and contains that same hull after
straightening in its actual monodromy cover. -/
theorem exists_original_nonnelementary_hull_anchor
    (x : ℍ) (hNonElem : ¬ IsCyclic Γ) :
    ∃ (Λ : Subgroup PSL2) (T : Set (OrbitSurface l.group)),
      Λ ≤ Γ ∧ Λ.FG ∧ ¬ IsCyclic Λ ∧ IsCompact T ∧ π x ∈ T ∧ IsConnected T ∧
      A (π '' CoreCover.coreDomain Λ) ≠ 0 ∧
      ∀ Ω : Set (OrbitSurface l.group), T ⊆ Ω →
        ¬ IsCyclic (originalDomainPSLGroup Γ l Ω x) ∧
        π '' CoreCover.coreDomain Λ ⊆ π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l Ω x) := by
  classical
  let : Nontrivial Γ := not_subsingleton_iff_nontrivial.mp fun hs => by
    let := hs
    exact hNonElem inferInstance
  obtain ⟨a,ha⟩ := exists_ne (1 : Γ)
  have ha' : a.val ≠ 1 := fun h => ha (Subtype.ext h)
  obtain ⟨c,_,_,hc⟩ :=
    WP.V5.RootedHolonomy.PositiveFrame.exists_cyclic_centralizer Γ a.val a.property ha'
  obtain ⟨b,hb⟩ : ∃ b : Γ, ¬ Commute a.val b.val := by
    by_contra! hAll
    have he : Γ ≤ Subgroup.zpowers c := fun b hb => (hc b hb).mp (hAll ⟨b,hb⟩)
    exact hNonElem (isCyclic_of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective he))
  let B : Finset PSL2 := {a.val,b.val}
  let Λ := Subgroup.closure (B : Set PSL2)
  have haΛ : a.val ∈ Λ := Subgroup.subset_closure (by simp [B])
  have hbΛ : b.val ∈ Λ := Subgroup.subset_closure (by simp [B])
  have hΛ : Λ ≤ Γ := (Subgroup.closure_le Γ).mpr (by
    intro c hc
    simp only [Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact a.property
    · exact b.property)
  have hFG : Λ.FG := ⟨B,rfl⟩
  have hnΛ : ¬ IsCyclic Λ := fun h => by
    let : IsCyclic Λ := h
    have hm : IsMulCommutative Λ := inferInstance
    exact hb (congrArg Subtype.val (hm.is_comm.comm (⟨a.val,haΛ⟩ : Λ) ⟨b.val,hbΛ⟩))
  let : DiscreteTopology Λ := DiscreteTopology.of_subset (inferInstance : DiscreteTopology Γ) hΛ
  let : IsCancelSMul Λ ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro a z ha
    let e := Subgroup.inclusion hΛ
    apply Subgroup.inclusion_injective hΛ
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha
  obtain ⟨T,hTC,hTx,hTconn,hT⟩ := exists_compact_original_axes_generator_anchor Γ l x Λ hΛ hFG
  let lift := CoherentLift.restrictLift l Λ hΛ
  let I := π '' interior (CoreCover.coreDomain Λ)
  have hI : IsOpen I := (OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap _ isOpen_interior
  have hNI : I.Nonempty :=
    (StrongFGCore.Classical.finitelyGenerated_core_geometry Λ
      lift hFG hnΛ).1.image π
  have hPos : A (π '' CoreCover.coreDomain Λ) ≠ 0 :=
    ne_of_gt ((hI.measure_pos A hNI).trans_le (measure_mono (image_mono interior_subset)))
  refine ⟨Λ,T,hΛ,hFG,hnΛ,hTC,hTx,hTconn,hPos,fun Ω hSub => ?_⟩
  obtain ⟨hIncl,hHull⟩ := hT Ω hSub
  exact ⟨fun h => by
    let := h
    exact hnΛ (isCyclic_of_injective (Subgroup.inclusion hIncl) (Subgroup.inclusion_injective hIncl)),hHull⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
