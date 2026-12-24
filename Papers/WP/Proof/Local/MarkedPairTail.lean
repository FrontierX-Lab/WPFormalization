import Papers.WP.Proof.Local.MarkedArmTail

/-! Combine the two arms at the actual common ancestor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def pairEvent (u v : List ℕ) (R x : ℝ) : Set FiniteTree :=
  {t | x ≤ |R⁻¹ * (ordinarySpatialRankLabel u t - ordinarySpatialRankLabel v t)|}

theorem pair_tail {s : MarkedSpatialShape} (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    {N D : ℕ} (hn : 0 < N) {a b : ℝ} (h₁ : s.code ∉ badPrefix 1 D a)
    (h₂ : s.code ∉ badPrefix 23 D b) {u v : List ℕ}
    (hu : u ∈ s.cylinder.rankPaths) (hv : v ∈ s.cylinder.rankPaths)
    (hdu : u.length ≤ D) (hdv : v.length ≤ D) {R L : ℝ} (hR : 1 ≤ R)
    (ha : a ≤ L * R ^ 2) (hb : b ≤ L * R ^ 2)
    (h₃ : (↑(u.length - shared u v) : ℝ) ≤ L * R ^ 2)
    (h₄ : (↑(v.length - shared v u) : ℝ) ≤ L * R ^ 2) {x : ℝ} (hx : 0 < x) :
    let μ := ChildLaw.conditionedChild N
    let A := {t | ordinaryMarkedWordReadout t = s.code}
    μ (pairEvent u v R x ∩ A) ≤ μ A * (2 * armRate L (x/2)) := by
  intro μ A
  have hsub : pairEvent u v R x ⊆ armEvent u v R (x/2) ∪ armEvent v u R (x/2) := by
    intro t ht
    change x ≤ |R⁻¹ * (_ - _)| at ht
    by_contra! h
    simp only [Set.mem_union,armEvent,Set.mem_ofPred_eq,not_or,not_le] at h
    rw [fork_comm v u] at h
    apply (not_lt.mpr ht)
    rw [show R⁻¹ * (ordinarySpatialRankLabel u t - ordinarySpatialRankLabel v t) =
      R⁻¹ * (ordinarySpatialRankLabel u t - ordinarySpatialRankLabel (fork u v) t) -
      R⁻¹ * (ordinarySpatialRankLabel v t - ordinarySpatialRankLabel (fork u v) t) by ring]
    exact (abs_sub _ _).trans_lt ((add_lt_add h.1 h.2).trans_eq (add_halves _))
  rw [two_mul,mul_add]
  have hm' := Set.inter_subset_inter_left A hsub
  rw [Set.union_inter_distrib_right] at hm'
  refine (measure_mono hm').trans ?_
  exact (measure_union_le _ _).trans (add_le_add
    (arm_tail hs hn h₁ h₂ hu hdu v hR ha hb h₃ (half_pos hx))
    (arm_tail hs hn h₁ h₂ hv hdv u hR ha hb h₄ (half_pos hx)))

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
