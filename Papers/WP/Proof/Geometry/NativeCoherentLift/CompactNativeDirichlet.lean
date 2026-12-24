import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.Exhaustion
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry

/-! The compact native projective quotient gives one bounded closed
Dirichlet cell, cut out by finitely many original projective bisectors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

/-- The actual closed center cell of a projective deck. -/
def nativeClosedDirichlet (Γ : Subgroup PSL2) : Set ℍ :=
  {x | ∀ a : Γ, dist x UpperHalfPlane.I ≤ dist x (a • UpperHalfPlane.I)}

/-- A compact quotient supplies an exact finite set of original deck
comparisons for its closed center cell. -/
theorem compact_native_closed_dirichlet_finite
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
    [CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))] :
    IsCompact (nativeClosedDirichlet Γ) ∧
      ∃ F : Finset Γ, nativeClosedDirichlet Γ =
        {x | ∀ a ∈ F, dist x UpperHalfPlane.I ≤ dist x (a • UpperHalfPlane.I)} := by
  classical
  let S := nativeSurfaceGroup Γ hTF
  let z := UpperHalfPlane.I
  obtain ⟨n, hn⟩ := compact_subset_openPatchImage S
    (isCompact_univ : IsCompact (univ : Set (OrbitSurface S)))
  let m : ℕ := n + 1
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  let C := nativeClosedDirichlet Γ
  let D : Set Γ := {a | dist z (a • z) ≤ 2 * (m : ℝ)}
  have hD : D.Finite := by
    refine ((actualFullWindow S (2 * m)).atoms.finite_toSet.preimage
      (show Function.Injective (Subtype.val : Γ → PSL2) from Subtype.val_injective).injOn).subset ?_
    intro a ha
    change (a : PSL2) ∈ (actualFullWindow S (2 * m)).atoms
    have hBound : displacement (a : PSL2) ≤ ((2 * m : ℕ) : ℝ) := by
      push_cast
      exact ha
    exact (mem_actualFullWindow S _ _).mpr ⟨a.property, hBound⟩
  let F := hD.toFinset
  let L : Set ℍ := {x | ∀ a ∈ F, dist x z ≤ dist x (a • z)}
  have hC : C ⊆ ball z (n : ℝ) := by
    intro x hx
    obtain ⟨y, hy, hπ⟩ := hn (mem_univ (projection S x))
    obtain ⟨a, ha⟩ := (projection_eq_iff S y x).mp hπ
    have hDist : dist x (a • z) = dist y z := by
      rw [← ha]
      exact (isometry_smul ℍ (a : PSL2)).dist_eq y z
    exact (show dist x z ≤ dist x (a • z) from hx a).trans_lt (hDist.symm ▸ hy)
  have hCL : C ⊆ L := fun _ hx a _ => hx a
  have hLC' (x : ℍ) (hx : x ∈ L) (hmx : dist x z ≤ (m : ℝ)) : x ∈ C := by
    intro a
    by_cases ha : a ∈ F
    · exact hx a ha
    · have hFar : 2 * (m : ℝ) < dist z (a • z) := by
        apply lt_of_not_ge
        intro he
        exact ha (hD.mem_toFinset.mpr he)
      linarith only [hFar, hmx, dist_triangle z x (a • z), dist_comm z x]
  have hLz : z ∈ L := by intro a ha; rw [dist_self]; exact dist_nonneg
  have hSeg {x : ℍ} (hx : x ∈ L) (t : Icc (0 : ℝ) 1) : kleinSegment z x t ∈ L := by
    intro a ha
    apply (dist_le_iff_klein_halfplane z (a • z) _).mpr
    rw [klein_kleinSegment]
    exact convex_klein_halfplane z (a • z)
      ((dist_le_iff_klein_halfplane z (a • z) z).mp (hLz a ha))
      ((dist_le_iff_klein_halfplane z (a • z) x).mp (hx a ha))
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  have hLC : L ⊆ C := by
    intro x hx
    by_cases hmx : dist x z ≤ (m : ℝ)
    · exact hLC' x hx hmx
    · let f (t : Icc (0 : ℝ) 1) := dist (kleinSegment z x t) z
      have hCont : Continuous f :=
        ((continuous_kleinSegment z).comp (continuous_const.prodMk continuous_id)).dist continuous_const
      have h0 : (0 : ℝ) ∈ range f := ⟨⟨0, by norm_num⟩, by simp only [f, kleinSegment_zero, dist_self]⟩
      have h1 : dist x z ∈ range f := ⟨⟨1, by norm_num⟩, by simp only [f, kleinSegment_one]⟩
      obtain ⟨t, ht⟩ := (isPreconnected_range hCont).ordConnected.out h0 h1 ⟨hm.le, (lt_of_not_ge hmx).le⟩
      have hMem := hC (hLC' _ (hSeg hx t) ht.le)
      change dist (kleinSegment z x t) z < (n : ℝ) at hMem
      change dist (kleinSegment z x t) z = (m : ℝ) at ht
      norm_num [m] at ht
      linarith
  have hClosed : IsClosed C := by
    have hEq : C = ⋂ a : Γ, {x : ℍ | dist x z ≤ dist x (a • z)} := by ext x; simp [C, nativeClosedDirichlet, z]
    rw [hEq]
    exact isClosed_iInter (fun a => isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const))
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset hClosed (hC.trans ball_subset_closedBall),
    ⟨F, Subset.antisymm hCL hLC⟩⟩

end WP.V5.Stage1.CoherentLift
