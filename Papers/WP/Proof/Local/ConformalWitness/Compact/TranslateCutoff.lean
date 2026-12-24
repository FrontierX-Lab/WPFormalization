import Papers.WP.Proof.Local.ConformalWitness.FullWindows
import Papers.WP.Proof.Local.Representation.QuotientArea
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge

/-! Deck collisions of actual bounded hyperbolic pieces are determined by a
single finite FULL displacement window of the SAME quotient group. -/

noncomputable section

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.Compact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup

/-- A literal translate collision in the original hyperbolic plane. -/
def collides (K : Set ℍ) (g : PSL2) : Prop := ∃ z ∈ K, g • z ∈ K

theorem displacement_le_twice_of_collides {K : Set ℍ} {R : ℝ}
    (hK : K ⊆ Metric.closedBall UpperHalfPlane.I R) {g : PSL2} (hg : collides K g) :
    displacement g ≤ 2 * R := by
  obtain ⟨z, hz, hgz⟩ := hg
  have h1 := hK hz
  have h2 := hK hgz
  change dist z UpperHalfPlane.I ≤ R at h1
  change dist (g • z) UpperHalfPlane.I ≤ R at h2
  change dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ _
  calc
    _ ≤ dist UpperHalfPlane.I (g • z) + dist (g • z) (g • UpperHalfPlane.I) :=
      dist_triangle _ _ _
    _ = dist (g • z) UpperHalfPlane.I + dist z UpperHalfPlane.I := by
      rw [(isometry_smul ℍ g).dist_eq, dist_comm UpperHalfPlane.I (g • z)]
    _ ≤ 2 * R := by linarith

theorem mem_full_window_of_collides (Gamma : SurfaceGroup) {K : Set ℍ} (n : ℕ)
    (hK : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) {g : PSL2}
    (hg : g ∈ Gamma.val.group) (hc : collides K g) :
    g ∈ (actualFullWindow Gamma (2 * n)).atoms := by
  apply (mem_actualFullWindow Gamma (2 * n) g).mpr
  refine ⟨hg, ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using displacement_le_twice_of_collides hK hc

/-- Exact original orbit fibers on K, recognized in one finite full window. -/
theorem projection_eq_iff_full_window (Gamma : SurfaceGroup) {K : Set ℍ} (n : ℕ)
    (hK : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) {z w : ℍ}
    (hz : z ∈ K) (hw : w ∈ K) :
    projection Gamma z = projection Gamma w ↔
      ∃ g : PSL2, g ∈ (actualFullWindow Gamma (2 * n)).atoms ∧ g • z = w := by
  rw [projection_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, mem_full_window_of_collides Gamma n hK g.property ⟨z, hz, hg ▸ hw⟩, hg⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨⟨g, ((mem_actualFullWindow Gamma (2 * n) g).mp hg).1⟩, he⟩

/-- Injectivity on the actual bounded patch is an exact finite-window test.
Every nonidentity collision is excluded; freeness is proved from the group's
normal discrete/torsion-free conditions rather than supplied as a new field. -/
theorem projection_injOn_iff_no_window_collision (Gamma : SurfaceGroup) {K : Set ℍ}
    (n : ℕ) (hK : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) :
    InjOn (projection Gamma) K ↔
      ∀ g ∈ (actualFullWindow Gamma (2 * n)).atoms, g ≠ 1 → ¬collides K g := by
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  constructor
  · intro hi g hg hne
    rintro ⟨z, hz, hgz⟩
    have hmem := ((mem_actualFullWindow Gamma (2 * n) g).mp hg).1
    have he : g • z = z := hi hgz hz (projection_smul Gamma ⟨g, hmem⟩ z)
    have hone : (⟨g, hmem⟩ : Deck Gamma) = 1 := IsCancelSMul.eq_one_of_smul he
    exact hne (congrArg Subtype.val hone)
  · intro hn z hz w hw he
    obtain ⟨g, hg, hzw⟩ := (projection_eq_iff_full_window Gamma n hK hz hw).mp he
    by_cases hone : g = 1
    · simpa only [hone, one_smul] using hzw
    · exact False.elim (hn g hg hone ⟨z, hz, hzw ▸ hw⟩)

end WP.V5.Local.ConformalWitness.Compact
