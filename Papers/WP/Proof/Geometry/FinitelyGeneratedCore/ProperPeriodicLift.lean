import Papers.WP.Proof.Geometry.HyperbolicWholeLoopLift
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The actual lift of a simple periodic cuff is a proper embedded line. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.FGCore

open WP.External.ShortLoopStraighteningGeometry WP.Topology.PeriodicPathLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops

variable (D : Subgroup SL(2, ℝ)) [DiscreteTopology D]

omit [DiscreteTopology D] in
private theorem wholeLift_formula_deck (F : C(unitInterval, ℍ)) (γ : D)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (t : ℝ) :
    wholeLift D F γ hγ t = (γ ^ Int.floor t) • F (fractionParameter t) := by
  have h := periodicExtension_formula (deckHomeomorph D γ) F
    (show F 1 = (deckHomeomorph D γ) (F 0) from hγ) t
  change wholeLift D F γ hγ t = _ at h
  rw [h,←map_zpow]
  rfl

/-- A genuinely periodic lift with infinite-order deck transformation
can meet a compact set during only finitely many integer periods. -/
theorem actual_wholeLift_isProperMap (F : C(unitInterval, ℍ)) (γ : D)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (hOrder : ¬IsOfFinOrder γ) :
    IsProperMap (wholeLift D F γ hγ) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(wholeLift D F γ hγ).continuous,?_⟩
  intro K hK
  let o := F 0
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨S,hS⟩ := (isCompact_range F.continuous).isBounded.subset_closedBall o
  let N := {n : ℤ | dist o ((γ ^ n) • o) ≤ R + S}
  have hN : N.Finite :=
    (finite_bounded_deck_displacement D o (R + S)).preimage
      (injective_zpow_iff_not_isOfFinOrder.mpr hOrder).injOn
  let T := ⋃ n ∈ N, Icc (n : ℝ) ((n : ℝ) + 1)
  have hT : IsCompact T := by
    have hEq : T = ⋃ n ∈ hN.toFinset, Icc (n : ℝ) ((n : ℝ) + 1) := by
      simp only [T,Set.Finite.mem_toFinset]
    rw [hEq]
    exact hN.toFinset.isCompact_biUnion (fun _ _ => isCompact_Icc)
  refine hT.of_isClosed_subset (hK.isClosed.preimage (wholeLift D F γ hγ).continuous) ?_
  intro t ht
  let n := Int.floor t
  have htK : wholeLift D F γ hγ t ∈ K := ht
  have hBound : dist (wholeLift D F γ hγ t) o ≤ R := hR htK
  let a := F (fractionParameter t)
  have ha : dist a o ≤ S := hS (mem_range_self _)
  have hEq : wholeLift D F γ hγ t = (γ ^ n) • a := wholeLift_formula_deck D F γ hγ t
  have hIsom : Isometry (fun w : ℍ => (γ ^ n) • w) :=
    isometry_smul ℍ ((γ ^ n : D) : SL(2, ℝ))
  have hn : n ∈ N := by
    change dist o ((γ ^ n) • o) ≤ R + S
    calc
      dist o ((γ ^ n) • o) ≤ dist o (wholeLift D F γ hγ t) +
          dist (wholeLift D F γ hγ t) ((γ ^ n) • o) := dist_triangle _ _ _
      _ ≤ R + S := by rw [dist_comm o, hEq, hIsom.dist_eq]; exact add_le_add (hEq ▸ hBound) ha
  exact mem_iUnion₂.mpr ⟨n,hn,Int.floor_le t,(Int.lt_floor_add_one t).le⟩

variable [IsCancelSMul D ℍ]

/-- The original half-open simplicity and free deck action make the
same actual proper periodic lift a closed embedding. -/
theorem actual_simple_wholeLift_closedEmbedding
    (f : ClosedLoop (OrbitSurface D)) (hSimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection D (F t) = f.map t)
    (γ : D) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (hOrder : ¬IsOfFinOrder γ) :
    IsClosedEmbedding (wholeLift D F γ hγ) := by
  have hFree (n : ℤ) (hn : n ≠ 0) (z : ℍ) : ((deckHomeomorph D γ) ^ n) z ≠ z := by
    intro he
    rw [←map_zpow] at he
    change (γ ^ n) • z = z at he
    have hPow : γ ^ n = 1 := IsCancelSMul.eq_one_of_smul he
    have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hOrder
    exact hn (hinj (hPow.trans (zpow_zero γ).symm))
  have hInj := periodicExtension_injective_of_simple (deckHomeomorph D γ) F hγ
    (OrbitSurface.projection D) (OrbitSurface.projection_smul D γ) f hSimple hF hFree
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (wholeLift D F γ hγ).continuous hInj (actual_wholeLift_isProperMap D F γ hγ hOrder).isClosedMap

/-- Every deck element sending one marked point into this actual lifted
line is a power of the original cuff deck. -/
theorem actual_wholeLift_deck_at_base_is_power
    (f : ClosedLoop (OrbitSurface D)) (hSimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection D (F t) = f.map t)
    (γ : D) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) {δ : D}
    (hδ : δ • F 0 ∈ range (wholeLift D F γ hγ)) :
    δ ∈ Subgroup.zpowers γ := by
  obtain ⟨t,ht⟩ := hδ
  have hp : f.map (fractionParameter t) = f.map 0 := by
    rw [←hF,←hF]
    rw [←periodicExtension_projection (deckHomeomorph D γ) F hγ
      (OrbitSurface.projection D) (OrbitSurface.projection_smul D γ)]
    change OrbitSurface.projection D (wholeLift D F γ hγ t) = OrbitSurface.projection D (F 0)
    rw [ht,OrbitSurface.projection_smul]
  have h0 : (0 : unitInterval) ∈ Ico (0 : unitInterval) 1 := by simp
  have hFrac := hSimple (fractionParameter_mem_Ico t) h0 hp
  rw [wholeLift_formula_deck D F γ hγ,hFrac] at ht
  exact Subgroup.mem_zpowers_iff.mpr ⟨Int.floor t,IsCancelSMul.right_cancel _ _ _ ht⟩

end WP.V5.Stage1.FGCore
