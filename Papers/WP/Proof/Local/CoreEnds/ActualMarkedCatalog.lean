import Papers.WP.Proof.Local.CoreEnds.ActualCatalog
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Topology.ActualMarkedBoundaryPrimitiveClass
import Mathlib.Algebra.Group.Int.Units

/-! Every literal compact-core mark represents the corresponding original geometric end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.CoreEnds

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

/-- Reorient a genuine primitive end without changing its physical carrier. -/
def CoreEnd.reverse {Γ : SurfaceGroup} (E : CoreEnd Γ) : CoreEnd Γ := by
  cases E with
  | funnel a ha =>
    let b : PSLAxis Γ := {
      deck := a.deck⁻¹
      axis := fun t => a.axis (-t)
      isometry := a.isometry.comp (Isometry.of_dist_eq fun s t => by simp only [dist_neg_neg])
      period := a.period
      period_pos := a.period_pos
      translates := by
        intro t
        change ((a.deck : PSL2)⁻¹) • a.axis (-t) = a.axis (-(t+a.period))
        have h := a.translates (-(t+a.period))
        rw [show -(t+a.period) + a.period = -t by ring] at h
        apply (isometry_smul ℍ (a.deck : PSL2)).injective
        change (a.deck : PSL2) • ((a.deck : PSL2)⁻¹ • a.axis (-t)) =
          (a.deck : PSL2) • a.axis (-(t + a.period))
        rw [smul_inv_smul,h]
      primitive := by
        intro g n hn he
        apply a.primitive g⁻¹ n hn
        simpa only [inv_pow,inv_inv] using congrArg Inv.inv he }
    exact .funnel b (by rintro _ ⟨t,rfl⟩; exact ha (mem_range_self (-t)))
  | cusp g hg hAx hPrim =>
    refine .cusp g⁻¹ (by simpa using hg) ?_ ?_
    · intro h
      apply hAx
      simpa using WP.V5.Local.CuspLabels.isAxial_inv h
    · intro h n hn he
      apply hPrim h⁻¹ n hn
      simpa only [inv_pow,inv_inv] using congrArg Inv.inv he

@[simp] theorem CoreEnd.reverse_generator {Γ : SurfaceGroup} (E : CoreEnd Γ) :
    E.reverse.generator = E.generator⁻¹ := by cases E <;> rfl

/-- The original signed end element, for either allowed orientation. -/
def CoreEnd.orient {Γ : SurfaceGroup} (E : CoreEnd Γ) (ε : ℤ) : CoreEnd Γ :=
  if ε = 1 then E else E.reverse

theorem CoreEnd.orient_generator {Γ : SurfaceGroup} (E : CoreEnd Γ) (ε : ℤ) (hε : IsUnit ε) :
    (E.orient ε).generator = E.generator ^ ε := by
  rcases Int.isUnit_iff.mp hε with h | h <;> simp [h,CoreEnd.orient]

/-- The same coherent lift expressed on an equal original matrix subgroup. -/
def coherentLiftOnEqualSubgroup {G : Subgroup PSL2} (l : SL2Lift G)
    (D : Subgroup SL(2, ℝ)) (hD : D = l.group) : SL2Lift G where
  group := D
  equivalence := (MulEquiv.subgroupCongr hD).trans l.equivalence
  projects x := l.projects (MulEquiv.subgroupCongr hD x)

section ActualCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "J" => markedIndex Δ F z

variable (hD : pieceGroup Δ F z = l.group)
variable (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))

local notation "L" => coherentLiftOnEqualSubgroup l D hD

include hs hd hz hD hC

/-- A cusp or axis mark of the genuine compact core gives an original
primitive end of its actual PSL group, with the original axis if present. -/
def actualMarkedCoreEnd (i : J) : CoreEnd Γ := by
  let m := L
  let : IsCancelSMul m.group ℍ := SubgroupLoops.free_of_le D Δ (pieceGroup_le Δ F z)
  cases i with
  | inl k =>
    let a := markedBoundaryPrimitiveAxis Δ F hs hd z hz k
    refine .funnel (CoreSL.axisToPSL Γ m a) ?_
    change range a.axis ⊆ frontier (CoreCover.coreDomain (Deck Γ))
    rw [← hC]
    exact markedBoundaryPrimitiveAxis_range Δ F hs hd z hz k
  | inr c => exact parabolicEnd Γ m c

theorem actualMarkedCoreEnd_generator (i : J) :
    (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC i).generator =
      (L).equivalence (markedEndDeck Δ F hs hd z hz i) := by
  cases i <;> rfl

/-- The original physical marked circles exhaust the peripheral elements
in the literal original PSL group, including all conjugate powers. -/
theorem actualMarkedCoreEnd_exhaustive (g : Deck Γ) (hg : CorePeripheral Γ g) :
    ∃ (i : J) (x : Deck Γ) (n : ℤ),
      g = x * (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC i).generator ^ n * x⁻¹ := by
  let m := L
  let : DiscreteTopology m.group := SubgroupLoops.discrete_of_le D Δ (pieceGroup_le Δ F z)
  let : IsCancelSMul m.group ℍ := SubgroupLoops.free_of_le D Δ (pieceGroup_le Δ F z)
  rcases hg with ⟨hAx,hFr⟩ | ⟨hne,hna⟩
  · obtain ⟨c,x,n,hn⟩ := boundary_end_covers Γ m g hAx hFr
    let c' : BoundaryPrimitiveClass D C := ⟨c.val,hC.symm ▸ c.property⟩
    obtain ⟨k,hk⟩ := markedBoundaryPrimitiveClass_surjective Δ F hs hd z hz c'
    let a := markedBoundaryPrimitiveAxis Δ F hs hd z hz k
    have hK : Classes.classOf D a = c.val := congrArg Subtype.val hk
    have hClass := (Classes.class_eq_iff D a (Classes.representative D c.val)).mp
      (hK.trans (Classes.class_representative D c.val).symm)
    obtain ⟨δ,hδ⟩ := hClass
    let y := CoreSL.axisDeckEquiv Γ m δ
    let b := (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (.inl k)).generator
    let c₀ := (boundaryEnd Γ m c).generator
    have hB : b = (CoreSL.axisDeckEquiv Γ m) a.deck := rfl
    have hC₀ : c₀ = (CoreSL.axisDeckEquiv Γ m)
        (Classes.representative D c.val).deck := rfl
    have hConj : c₀ = y * b * y⁻¹ ∨ c₀ = y * b⁻¹ * y⁻¹ := by
      rw [hB,hC₀]
      rcases hδ with hδ | hδ
      · left
        simpa only [y,map_mul,map_inv] using congrArg (CoreSL.axisDeckEquiv Γ m) hδ
      · right
        simpa only [y,map_mul,map_inv] using congrArg (CoreSL.axisDeckEquiv Γ m) hδ
    obtain ⟨j,hj⟩ := conj_power_or_inv c₀ b y hConj n
    refine ⟨.inl k,x*y,j,?_⟩
    change g = (x*y) * b^j * (x*y)⁻¹
    change g = x * c₀^n * x⁻¹ at hn
    rw [hn,hj]
    group
  · obtain ⟨c,x,n,h⟩ := parabolic_end_covers Γ m g hne hna
    exact ⟨.inr c,x,n,h⟩

/-- Enumerate exactly the genuine original marked ends with their
transported orientations, retaining exhaustiveness in the same PSL group. -/
def actualOrientedMarkedCatalog {b : ℕ} (e : Fin b ≃ J) (ε : Fin b → ℤ)
    (hε : ∀ j, IsUnit (ε j)) : CoreEndCatalog Γ b where
  ends j := (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (e j)).orient (ε j)
  exhaustive g hg := by
    obtain ⟨i,x,n,hn⟩ := actualMarkedCoreEnd_exhaustive Δ F hs hd z hz Γ l hD hC g hg
    let j := e.symm i
    have hj : e j = i := e.apply_symm_apply i
    let A := actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (e j)
    have hA : g = x * A.generator ^ n * x⁻¹ := by
      dsimp [A]
      rwa [hj]
    rcases Int.isUnit_iff.mp (hε j) with h | h
    · refine ⟨j,x,n,?_⟩
      change g = x * (A.orient (ε j)).generator ^ n * x⁻¹
      rw [CoreEnd.orient_generator _ _ (hε j),h,zpow_one]
      exact hA
    · refine ⟨j,x,-n,?_⟩
      change g = x * (A.orient (ε j)).generator ^ (-n) * x⁻¹
      rw [CoreEnd.orient_generator _ _ (hε j),h,zpow_neg_one,inv_zpow,zpow_neg,inv_inv]
      exact hA

theorem actualOrientedMarkedCatalog_generator {b : ℕ} (e : Fin b ≃ J) (ε : Fin b → ℤ)
    (hε : ∀ j, IsUnit (ε j)) (j : Fin b) :
    ((actualOrientedMarkedCatalog Δ F hs hd z hz Γ l hD hC e ε hε).ends j).generator =
      (L).equivalence ((markedEndDeck Δ F hs hd z hz (e j)) ^ ε j) := by
  change ((actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (e j)).orient (ε j)).generator = _
  rw [CoreEnd.orient_generator _ _ (hε j),actualMarkedCoreEnd_generator,map_zpow]

end ActualCut
end WP.V5.Local.CoreEnds
