import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalMissingTypes

/-! Bound the genuine volume by the full child recursion and identify equality by realized cuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


open Leading.Fixed.Trinion

local notation "C₀" => census hS hd i σ

variable (hr : 1 < pantsDimension S.g S.n) {L : List ℝ} (B : BoundaryList S i L)

theorem returnKind_mem (k : Kind S.g L) :
    k ∈ Set.range (returnKind hS hd i σ hr B) ↔
      ∃ (e : (C₀).Bend) (K : NeckCut S 2 ((C₀).bendCode e)), cutKind hS hd i σ B e K = k := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(seedWord_mem v).choose,(bend_cut _ _ _ _ hr _).some,rfl⟩
  rintro ⟨e,K,rfl⟩
  let w := (C₀).bendCode e
  let v : returnOrbits hS hd i σ := ⟨orbit S.G w,w,⟨e,rfl⟩,rfl⟩
  exact ⟨v,returnKind_eq hS hd i σ hr B v e (mem_orbit_self w) K⟩

theorem typeVolume_stable (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) (k : Kind g L)
    (hk : 0 < typeVolume g x L k) : (k = none → 0 < g) ∧ ¬ vacant (kindData g L k) := by
  have hg : k = none → 0 < g := by
    rintro rfl
    by_contra hn
    simp [typeVolume,loopCutVolume,Nat.eq_zero_of_le_zero (le_of_not_gt hn)] at hk
  refine ⟨hg,fun h => ?_⟩
  rw [typeVolume_integral g hx L k hg] at hk
  have he (t s : ℝ) : insideDensity g x L k (t,s) = 0 := by
    rw [insideDensity,Description.content_of_unstable _ (h _),mul_zero]
  simp [he] at hk

include hr B in
theorem interiorMass_le :
    (interiorMass hS hd i σ).toReal ≤ twoCutVolume S.g (S.L i) L := by
  rw [← twoCut_detected hS hd i σ hr B]
  exact le_add_of_nonneg_right (missingMass_nonneg _ _ _ _ _ _)

include hr in
theorem interiorMass_iff :
    (interiorMass hS hd i σ).toReal = twoCutVolume S.g (S.L i) L ↔
      ∀ k : Kind S.g L, 0 < typeVolume S.g (S.L i) L k →
        ∃ (e : (C₀).Bend) (K : NeckCut S 2 ((C₀).bendCode e)), cutKind hS hd i σ B e K = k := by
  rw [← twoCut_detected hS hd i σ hr B,eq_comm,add_eq_left,missingMass_zero_iff]
  simp_rw [returnKind_mem]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
