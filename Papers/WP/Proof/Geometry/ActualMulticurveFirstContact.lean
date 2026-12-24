import Papers.WP.Proof.Geometry.ActualLiftLineNearestPair
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! A nonempty original finite simple multicurve on an actual noncyclic
surface has a first contact of distinct genuine lift tubes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- For a simple physical primitive geodesic, the actual stabilizer
of its written lift is exactly its original period group. -/
theorem axisLift_eq_original_iff_mem_primitive_period
    (c : Classes.Primitive Δ)
    (hs : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (g : Δ) :
    axisLift Δ c g = axisLift Δ c 1 ↔
      g ∈ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck) := by
  let u := Classes.representative Δ c
  let b := (deckEquiv Δ).symm u.deck
  constructor
  · intro h
    have hz : g • u.axis 0 ∈ axisLift Δ c 1 := h ▸
      (mem_axisLift Δ c g _).mpr ⟨0,rfl⟩
    obtain ⟨t,ht⟩ := (mem_axisLift Δ c 1 _).mp hz
    have he : u.axis t = g • u.axis 0 := by simpa only [one_smul] using ht
    obtain ⟨r,m,hr,hm⟩ := axis_period_reduction Δ c t
    change u.axis t = b^m • u.axis r at hm
    have hProj : (OrbitSurface.projection Δ ∘ u.axis) r =
        (OrbitSurface.projection Δ ∘ u.axis) 0 := by
      change OrbitSurface.projection Δ (u.axis r) = OrbitSurface.projection Δ (u.axis 0)
      rw [←OrbitSurface.projection_smul Δ (b^m),←hm,he,OrbitSurface.projection_smul]
    have hr0 : r = 0 := hs hr ⟨le_rfl,u.period_pos⟩ hProj
    rw [hr0] at hm
    have hEq : b^m = g := IsCancelSMul.right_cancel _ _ _ (hm.symm.trans he)
    exact ⟨m,hEq⟩
  · rintro ⟨m,rfl⟩
    simpa only [one_mul] using axisLift_period_power Δ c 1 m

variable [DiscreteTopology Δ]

/-- Actual simple disjoint geodesics in a noncyclic group admit a positive
first contact radius, including the case of a single geodesic class. -/
theorem exists_actual_first_multicurve_contact
    (F : Finset (Classes.Primitive Δ)) (hF : F.Nonempty) (hNC : ¬ IsCyclic Δ)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d)) :
    ∃ r > 0,
      (∀ L ∈ liftLines Δ F, ∀ M ∈ liftLines Δ F, L ≠ M →
        Disjoint {z : ℍ | infDist z L < r} {z : ℍ | infDist z M < r}) ∧
      ∃ L ∈ liftLines Δ F, ∃ M ∈ liftLines Δ F, L ≠ M ∧
        ∃ z : ℍ, infDist z L = r ∧ infDist z M = r := by
  obtain ⟨c,hc⟩ := hF
  have hSome : ∃ g : Δ, axisLift Δ c g ≠ axisLift Δ c 1 := by
    by_contra! hAll
    apply hNC
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨(deckEquiv Δ).symm (Classes.representative Δ c).deck, top_unique ?_⟩
    intro g _
    exact (axisLift_eq_original_iff_mem_primitive_period Δ c (hs c hc) g).mp (hAll g)
  obtain ⟨g,hg⟩ := hSome
  apply exists_actual_first_lift_contact Δ F
  · intro _ hL _ hM hNe
    exact liftLines_pairwise_disjoint Δ F hs hd hL hM hNe
  · exact ⟨_,⟨c,hc,g,rfl⟩,_,⟨c,hc,1,rfl⟩,hg⟩

end WP.Geometry.HyperbolicModel.FiniteCut
