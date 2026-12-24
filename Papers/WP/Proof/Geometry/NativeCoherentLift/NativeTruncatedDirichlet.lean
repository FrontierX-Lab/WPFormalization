import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCellSurjection
import Papers.WP.Proof.Geometry.DirichletFiniteVertices
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeRadiusPatch

/-! The original noncompact radius patch is covered by its truncated Dirichlet
cell. In the Klein chart the cell is the intersection of a Euclidean ball with
finitely many actual deck half-spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.CompactTopology WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces

private theorem klein_norm_sq_rootDist (z : ℍ) :
    ‖klein z‖ ^ 2 = 1 - (Real.cosh (dist UpperHalfPlane.I z))⁻¹ ^ 2 := by
  have h : Real.cosh (dist UpperHalfPlane.I z) = kleinDenom z / (2 * z.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, neg_sq, one_pow,
      mul_one, kleinDenom]
    ring
  rw [h, inv_div, div_pow, mul_pow]
  have he := klein_normSq_identity z
  rw [Complex.normSq_eq_norm_sq] at he
  norm_num at he ⊢
  linarith only [he]

private theorem klein_norm_le_iff_rootDist_le (z w : ℍ) :
    ‖klein z‖ ≤ ‖klein w‖ ↔ dist UpperHalfPlane.I z ≤ dist UpperHalfPlane.I w := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    klein_norm_sq_rootDist, klein_norm_sq_rootDist]
  have hZ := Real.cosh_pos (dist UpperHalfPlane.I z)
  have hW := Real.cosh_pos (dist UpperHalfPlane.I w)
  rw [sub_le_sub_iff_left, sq_le_sq₀ (inv_pos.mpr hW).le (inv_pos.mpr hZ).le,
    inv_le_inv₀ hW hZ, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
    abs_of_nonneg dist_nonneg]

/-- A Euclidean radius measured in the original Klein coordinate. -/
def nativeKleinRadius (r : ℝ) : ℝ :=
  ‖klein (⟨⟨0, Real.exp r⟩, Real.exp_pos r⟩ : ℍ)‖

private theorem root_vertical_distance (r : ℝ) (hr : 0 ≤ r) :
    dist UpperHalfPlane.I (⟨⟨0, Real.exp r⟩, Real.exp_pos r⟩ : ℍ) = r := by
  rw [UpperHalfPlane.dist_of_re_eq (z := UpperHalfPlane.I)
    (w := (⟨⟨0, Real.exp r⟩, Real.exp_pos r⟩ : ℍ)) rfl]
  change dist (Real.log 1) (Real.log (Real.exp r)) = r
  rw [Real.log_one, Real.log_exp, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr]

theorem nativeKleinRadius_pos_lt_one {r : ℝ} (hr : 0 < r) :
    0 < nativeKleinRadius r ∧ nativeKleinRadius r < 1 := by
  refine ⟨?_, klein_norm_lt_one _⟩
  have h := (klein_norm_le_iff_rootDist_le
    (⟨⟨0, Real.exp r⟩, Real.exp_pos r⟩ : ℍ) UpperHalfPlane.I).not
  rw [root_vertical_distance r hr.le, dist_self, not_le, not_le] at h
  have hI : klein UpperHalfPlane.I = 0 := by apply Complex.ext <;> norm_num [klein, kleinDenom]
  unfold nativeKleinRadius
  simpa only [hI, norm_zero] using h.mpr hr

theorem nativeKlein_mem_closedBall {r : ℝ} (hr : 0 ≤ r) (z : ℍ) :
    klein z ∈ closedBall (0 : ℂ) (nativeKleinRadius r) ↔ z ∈ closedBall UpperHalfPlane.I r := by
  rw [mem_closedBall, dist_zero_right, nativeKleinRadius, klein_norm_le_iff_rootDist_le,
    root_vertical_distance r hr, mem_closedBall, dist_comm UpperHalfPlane.I z]

theorem nativeKlein_mem_sphere {r : ℝ} (hr : 0 ≤ r) (z : ℍ) :
    klein z ∈ sphere (0 : ℂ) (nativeKleinRadius r) ↔ z ∈ sphere UpperHalfPlane.I r := by
  rw [mem_sphere, dist_zero_right, nativeKleinRadius, le_antisymm_iff,
    klein_norm_le_iff_rootDist_le, klein_norm_le_iff_rootDist_le,
    root_vertical_distance r hr, ← le_antisymm_iff, mem_sphere, dist_comm UpperHalfPlane.I z]

def nativeTruncatedDirichlet (Γ : Subgroup PSL2) (r : ℝ) : Set ℍ :=
  closedBall UpperHalfPlane.I r ∩ nativeClosedDirichlet Γ

variable (Γ : Subgroup PSL2) [hDG : DiscreteTopology Γ] (hTF : TorsionFree Γ)

include hDG hTF

/-- The finite comparison window is enough on the exact original radius. -/
theorem exists_nativeTruncatedDirichlet_comparisons (r : ℝ) :
    ∃ F : Finset Γ, (nativeTruncatedDirichlet Γ r = closedBall UpperHalfPlane.I r ∩
      {x | ∀ a ∈ F, dist x UpperHalfPlane.I ≤ dist x (a • UpperHalfPlane.I)}) ∧
      ∀ (x : ℍ), x ∈ closedBall UpperHalfPlane.I r → ∀ a ∉ F,
        dist x UpperHalfPlane.I < dist x (a • UpperHalfPlane.I) := by
  classical
  let z := UpperHalfPlane.I
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt r
  let D : Set Γ := {a | dist z (a • z) ≤ 2 * (m : ℝ)}
  have hD : D.Finite := by
    refine ((actualFullWindow (nativeSurfaceGroup Γ hTF) (2 * m)).atoms.finite_toSet.preimage
      (show Function.Injective (Subtype.val : Γ → PSL2) from Subtype.val_injective).injOn).subset ?_
    intro a ha
    change (a : PSL2) ∈ (actualFullWindow (nativeSurfaceGroup Γ hTF) (2 * m)).atoms
    have hb : displacement (a : PSL2) ≤ ((2 * m : ℕ) : ℝ) := by
      push_cast
      exact ha
    exact (mem_actualFullWindow (nativeSurfaceGroup Γ hTF) _ _).mpr ⟨a.property, hb⟩
  let F := hD.toFinset
  have hStrict (x : ℍ) (hx : x ∈ closedBall z r) (a : Γ) (ha : a ∉ F) :
      dist x z < dist x (a • z) := by
    have hFar : 2 * (m : ℝ) < dist z (a • z) :=
      lt_of_not_ge fun he => ha (hD.mem_toFinset.mpr he)
    have hx' : dist x z ≤ r := hx
    linarith only [hFar, hx', hm, dist_triangle z x (a • z), dist_comm z x]
  refine ⟨F, Subset.antisymm (fun _ hx => ⟨hx.1, fun a _ => hx.2 a⟩) ?_, hStrict⟩
  rintro x ⟨hx, hF⟩
  exact ⟨hx, fun a => if ha : a ∈ F then hF a ha else (hStrict x hx a ha).le⟩

theorem klein_image_nativeTruncatedDirichlet (r : ℝ) (hr : 0 ≤ r) :
    ∃ F : Finset Γ, klein '' nativeTruncatedDirichlet Γ r =
      closedBall (0 : ℂ) (nativeKleinRadius r) ∩
        affineRegion (fun a : F => kleinComparisonAffine UpperHalfPlane.I (a.val • UpperHalfPlane.I)) := by
  obtain ⟨F, hF, _⟩ := exists_nativeTruncatedDirichlet_comparisons Γ hTF r
  refine ⟨F, ?_⟩
  rw [hF]
  ext w
  constructor
  · rintro ⟨x, ⟨hx, hC⟩, rfl⟩
    exact ⟨(nativeKlein_mem_closedBall hr x).mpr hx, fun a =>
      (dist_le_iff_klein_halfplane _ _ _).mp (hC a.val a.property)⟩
  · intro hw
    have hr1 : nativeKleinRadius r < 1 := klein_norm_lt_one _
    have hw1 : w ∈ ball (0 : ℂ) 1 := (closedBall_subset_ball hr1) hw.1
    let x := kleinHomeomorph.symm ⟨w, hw1⟩
    have hx : klein x = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw1⟩)
    refine ⟨x, ⟨(nativeKlein_mem_closedBall hr x).mp (hx.symm ▸ hw.1), ?_⟩, hx⟩
    intro a ha
    exact (dist_le_iff_klein_halfplane _ _ _).mpr
      (show kleinComparisonAffine _ _ (klein x) ≤ 0 from hx.symm ▸ hw.2 ⟨a, ha⟩)

/-- Projection of the exact truncated original cell gives the same radius patch. -/
theorem projection_image_nativeTruncatedDirichlet (r : ℝ) :
    projection (nativeSurfaceGroup Γ hTF) '' nativeTruncatedDirichlet Γ r =
      nativeRadiusPatch Γ hTF r := by
  apply Subset.antisymm
  · rintro p ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ hx.1
  · rintro p ⟨x, hx, rfl⟩
    let S := nativeSurfaceGroup Γ hTF
    let q := projection S
    let z := UpperHalfPlane.I
    obtain ⟨y, hy⟩ := native_closed_dirichlet_projection_surjective Γ hTF (q x)
    obtain ⟨a, ha⟩ := (projection_eq_iff S x y.val).mp hy.symm
    have hdist : dist y.val (a • z) = dist x z := by
      rw [← ha]
      exact (isometry_smul ℍ (a : PSL2)).dist_eq x z
    have hY : dist y.val z ≤ r := (y.property a).trans (hdist.trans_le hx)
    exact ⟨y.val, ⟨hY, y.property⟩, hy⟩

#print axioms nativeKlein_mem_sphere
#print axioms klein_image_nativeTruncatedDirichlet
#print axioms projection_image_nativeTruncatedDirichlet

end WP.V5.Stage1.CoherentLift
