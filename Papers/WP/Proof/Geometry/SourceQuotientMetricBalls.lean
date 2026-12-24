import Papers.WP.Proof.External.HyperbolicSurfacePacking
import Mathlib.Data.Set.Finite.Lemmas

/-! Metric balls and injective sheets in the actual quotient presentation,
including centers on actual geodesic boundary. -/

noncomputable section
set_option autoImplicit false
universe u
open Set Metric
open scoped UpperHalfPlane

namespace WP.External.HyperbolicPacking.QuotientSurface

private theorem deck_dist_bddBelow (S : QuotientSurface.{u}) (x y : ℍ) :
    BddBelow (range (fun δ : S.Γ => dist x (δ.val y))) :=
  ⟨0, by rintro _ ⟨δ, rfl⟩; exact dist_nonneg⟩

/-- The original quotient projection is distance nonincreasing on its domain. -/
theorem project_dist_le_on_domain (S : QuotientSurface.{u}) {x y : ℍ}
    (hx : x ∈ S.domain) (hy : y ∈ S.domain) :
    dist (S.project x) (S.project y) ≤ dist x y := by
  rw [S.quotient_distance x hx y hy]
  exact csInf_le (deck_dist_bddBelow S x y) ⟨1, rfl⟩

/-- Every original metric ball is the genuine image of the same upstairs
ball intersected with the exact source domain. -/
theorem project_image_domain_ball (S : QuotientSurface.{u}) {z : ℍ} (hz : z ∈ S.domain)
    (r : ℝ) : S.project '' (ball z r ∩ S.domain) = ball (S.project z) r := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
    exact (project_dist_le_on_domain S hxD hz).trans_lt hx
  · intro hp
    obtain ⟨x, hx, rfl⟩ := S.surjective_on_domain p
    have hpx : dist (S.project z) (S.project x) < r := by
      rwa [dist_comm]
    rw [S.quotient_distance z hz x hx] at hpx
    obtain ⟨v, ⟨δ, rfl⟩, hδ⟩ := (csInf_lt_iff
      (deck_dist_bddBelow S z x) (range_nonempty _)).mp hpx
    refine ⟨δ.val x, ⟨by rwa [mem_ball, dist_comm], S.invariant δ x hx⟩, ?_⟩
    exact ((S.fibers x hx (δ.val x) (S.invariant δ x hx)).mpr ⟨δ, rfl⟩).symm

private theorem deck_displacement_floor (S : QuotientSurface.{u}) (z : ℍ) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : S.Γ, δ ≠ 1 → d ≤ dist z (δ.val z) := by
  let s : Set S.Γ := {δ | dist z (δ.val z) ≤ 1 ∧ δ ≠ 1}
  let t : Set ℝ := insert 1 ((fun δ : S.Γ => dist z (δ.val z)) '' s)
  have hfin : t.Finite := ((S.proper_orbit z 1).subset (fun _ h => h.1)).image _ |>.insert _
  obtain ⟨d, hd, hmin⟩ := t.exists_min_image id hfin ⟨1, mem_insert _ _⟩
  have hdpos : 0 < d := by
    rcases (mem_insert_iff.mp hd) with rfl | h
    · norm_num
    · obtain ⟨δ, hδ, rfl⟩ := h
      exact dist_pos.mpr fun h => hδ.2 (S.free δ z h.symm)
  refine ⟨d, hdpos, fun δ hδ => ?_⟩
  by_cases h : dist z (δ.val z) ≤ 1
  · exact hmin _ (mem_insert_of_mem _ ⟨δ, ⟨h,hδ⟩, rfl⟩)
  · exact (hmin 1 (mem_insert _ _)).trans (le_of_not_ge h)

/-- Genuine local isometry at every point of the original domain. The
radius is chosen below the first nonidentity displacement. -/
theorem exists_project_isometry_on_domain_ball (S : QuotientSurface.{u}) (z : ℍ) :
    ∃ r : ℝ, 0 < r ∧ IsometryOn S.project (ball z r ∩ S.domain) := by
  obtain ⟨d, hd, hD⟩ := deck_displacement_floor S z
  let r := d / 4
  refine ⟨r, by dsimp [r]; positivity, ?_⟩
  intro x hx y hy
  refine (project_dist_le_on_domain S hx.2 hy.2).antisymm ?_
  rw [S.quotient_distance x hx.2 y hy.2]
  apply le_csInf (range_nonempty _)
  rintro _ ⟨δ, rfl⟩
  by_cases hδ : δ = 1
  · subst δ
    rfl
  · have h1 := dist_triangle x z y
    have h2 := dist_triangle z x (δ.val z)
    have h3 := dist_triangle x (δ.val y) (δ.val z)
    have h4 := δ.val.isometry.dist_eq y z
    rw [dist_comm z y] at h1
    rw [dist_comm z x] at h2
    have hX := mem_ball.mp hx.1
    have hY := mem_ball.mp hy.1
    dsimp [r] at hX hY
    linarith only [h1,h2,h3,h4,hD δ hδ,hX,hY]

end WP.External.HyperbolicPacking.QuotientSurface
