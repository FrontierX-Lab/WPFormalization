import Papers.WP.Proof.Geometry.HyperbolicMetric
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Compactness.Lindelof

/-!
# A Borel fundamental domain for the actual upper-half-plane action

The domain is constructed by taking a countable cover by open sets on which the
actual quotient projection is injective, and keeping the first such sheet above
each quotient point. This is an exact transversal, not just an almost-everywhere
fundamental domain, and its existence is proved from discreteness and freeness.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Topology Metric Set MeasureTheory

namespace WP.Geometry.HyperbolicModel.OrbitSurface

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem exists_countable_injective_open_cover :
    ∃ U : ℕ → Set ℍ, (∀ n, IsOpen (U n)) ∧
      (∀ n, Set.InjOn (projection Γ) (U n)) ∧ ∀ z : ℍ, ∃ n, z ∈ U n := by
  choose r hr hi using exists_ball_projection_isometry Γ
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun z : ℍ => ball z (r z)) (fun _ => isOpen_ball)
    (by intro z _; exact mem_iUnion.mpr ⟨z, mem_ball_self (hr z)⟩)
  refine ⟨fun n => ball (c n) (r (c n)), fun _ => isOpen_ball, ?_, ?_⟩
  · intro n x hx y hy hxy
    have h := (hi (c n)).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
    exact congrArg Subtype.val h
  · intro z
    exact mem_iUnion.mp (hc (mem_univ z))

/-- There is a genuine Borel transversal of the actual quotient projection:
its restriction to the transversal is bijective onto the orbit surface. -/
theorem exists_measurable_transversal :
    ∃ D : Set ℍ, MeasurableSet D ∧ Set.InjOn (projection Γ) D ∧
      projection Γ '' D = Set.univ := by
  classical
  obtain ⟨U, hUo, hUi, hUc⟩ := exists_countable_injective_open_cover Γ
  let V : ℕ → Set (OrbitSurface Γ) := fun n => projection Γ '' U n
  have hVo (n : ℕ) : IsOpen (V n) :=
    (isOpenQuotientMap_projection Γ).isOpenMap _ (hUo n)
  let D : Set ℍ := ⋃ n : ℕ, U n \ projection Γ ⁻¹' (⋃ m < n, V m)
  have hmem (z : ℍ) : z ∈ D ↔ ∃ n, z ∈ U n ∧ ∀ m < n, projection Γ z ∉ V m := by
    simp [D]
  have hD : MeasurableSet D := by
    apply MeasurableSet.iUnion
    intro n
    exact (hUo n).measurableSet.diff
      ((isOpen_iUnion fun m => isOpen_iUnion fun _ => hVo m).measurableSet.preimage
        (measurable_projection Γ))
  refine ⟨D, hD, ?_, ?_⟩
  · intro z hz w hw hzw
    obtain ⟨n, hzn, hzm⟩ := (hmem z).mp hz
    obtain ⟨m, hwm, hwn⟩ := (hmem w).mp hw
    have hnm : n = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hwn n hlt ⟨z, hzn, hzw⟩
      · exact hzm m hgt ⟨w, hwm, hzw.symm⟩
    subst m
    exact hUi n hzn hwm hzw
  · apply Set.eq_univ_of_forall
    intro x
    have hex : ∃ n, x ∈ V n := by
      obtain ⟨z, rfl⟩ := projection_surjective Γ x
      obtain ⟨n, hn⟩ := hUc z
      exact ⟨n, z, hn, rfl⟩
    obtain ⟨z, hzU, hzx⟩ := Nat.find_spec hex
    refine ⟨z, (hmem z).mpr ⟨Nat.find hex, hzU, ?_⟩, hzx⟩
    intro m hm hmV
    exact Nat.find_min hex hm (hzx ▸ hmV)

/-- A Borel fundamental domain chosen from the proved transversal construction. -/
def fundamentalDomain : Set ℍ := (exists_measurable_transversal Γ).choose

theorem measurable_fundamentalDomain : MeasurableSet (fundamentalDomain Γ) :=
  (exists_measurable_transversal Γ).choose_spec.1

theorem injOn_fundamentalDomain : Set.InjOn (projection Γ) (fundamentalDomain Γ) :=
  (exists_measurable_transversal Γ).choose_spec.2.1

theorem image_fundamentalDomain : projection Γ '' fundamentalDomain Γ = Set.univ :=
  (exists_measurable_transversal Γ).choose_spec.2.2

/-- Every orbit has exactly one group translate in the constructed domain.
Uniqueness of the group element uses freeness of the actual action. -/
theorem fundamentalDomain_existsUnique (z : ℍ) :
    ∃! γ : Γ, γ • z ∈ fundamentalDomain Γ := by
  have hz : projection Γ z ∈ projection Γ '' fundamentalDomain Γ := by
    rw [image_fundamentalDomain Γ]
    exact mem_univ _
  obtain ⟨w, hw, hwz⟩ := hz
  obtain ⟨γ, hγ⟩ := (projection_eq_iff Γ z w).mp hwz.symm
  have hγmem : γ • z ∈ fundamentalDomain Γ := by simpa only [hγ] using hw
  refine ⟨γ, hγmem, ?_⟩
  intro δ hδ
  apply IsCancelSMul.right_cancel δ γ z
  apply injOn_fundamentalDomain Γ hδ hγmem
  simp only [projection_smul]

/-- The exact Borel transversal is, in particular, a measure-theoretic
fundamental domain for the actual Poincaré area upstairs. -/
theorem isFundamentalDomain :
    MeasureTheory.IsFundamentalDomain Γ (fundamentalDomain Γ) volume :=
  MeasureTheory.IsFundamentalDomain.mk'
    (measurable_fundamentalDomain Γ).nullMeasurableSet (fundamentalDomain_existsUnique Γ)

end WP.Geometry.HyperbolicModel.OrbitSurface
