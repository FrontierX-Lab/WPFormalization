import Papers.WP.Proof.Geometry.CompactConvexFundamentalDomain
import Mathlib.Topology.Maps.Proper.Basic

/-! The compact planar side of a lifted frontier circle stays in the
original convex domain. The reason is an actual chord through every
point, with both endpoints on that compact set's frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Stage1.SupportRelativeCandidate

/-- Every point of a compact complex-plane set belongs to the real convex
hull of its actual frontier. The extreme points on one real line through
the given point supply the entire needed chord. -/
theorem compact_subset_convexHull_frontier (K : Set ℂ) (hK : IsCompact K) :
    K ⊆ convexHull ℝ (frontier K) := by
  intro z hz
  let L : ℝ → ℂ := fun t => z + (t : ℂ)
  have hIso : Isometry L := (isometry_add_left z).comp Complex.isometry_ofReal
  let T := L ⁻¹' K
  have hT : IsCompact T := hIso.isClosedEmbedding.isProperMap.isCompact_preimage hK
  have h₀ : (0 : ℝ) ∈ T := by change L 0 ∈ K; simpa [L] using hz
  obtain ⟨a,ha⟩ := hT.exists_isLeast ⟨0,h₀⟩
  obtain ⟨b,hb⟩ := hT.exists_isGreatest ⟨0,h₀⟩
  have hPre : IsOpen (L ⁻¹' interior K) := isOpen_interior.preimage hIso.continuous
  have hA : L a ∈ frontier K := by
    refine ⟨subset_closure ha.1,?_⟩
    intro hInt
    have haCl : a ∈ closure (Iio a) := by
      rw [closure_Iio]
      exact (show a ≤ a from le_rfl)
    obtain ⟨y,hy,hyLt⟩ := mem_closure_iff.mp haCl (L ⁻¹' interior K) hPre hInt
    have hyT : y ∈ T := by
      change L y ∈ K
      exact interior_subset (show L y ∈ interior K from hy)
    exact (not_le_of_gt (show y < a from hyLt)) (ha.2 hyT)
  have hB : L b ∈ frontier K := by
    refine ⟨subset_closure hb.1,?_⟩
    intro hInt
    have hbCl : b ∈ closure (Ioi b) := by
      rw [closure_Ioi]
      exact (show b ≤ b from le_rfl)
    obtain ⟨y,hy,hyGt⟩ := mem_closure_iff.mp hbCl (L ⁻¹' interior K) hPre hInt
    have hyT : y ∈ T := by
      change L y ∈ K
      exact interior_subset (show L y ∈ interior K from hy)
    exact (not_le_of_gt (show b < y from hyGt)) (hb.2 hyT)
  have hMem : (0 : ℝ) ∈ segment ℝ a b := by
    rw [segment_eq_uIcc,uIcc_of_le ((ha.2 h₀).trans (hb.2 h₀))]
    exact ⟨ha.2 h₀,hb.2 h₀⟩
  obtain ⟨s,t,hs,ht,hSum,hZero⟩ := hMem
  have hCoeff : s • (a : ℂ) + t • (b : ℂ) = 0 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_zero] using congrArg Complex.ofReal hZero
  have hEq : s • L a + t • L b = z := by
    change s • (z + (a : ℂ)) + t • (z + (b : ℂ)) = z
    rw [smul_add,smul_add]
    calc
      _ = (s • z + t • z) + (s • (a : ℂ) + t • (b : ℂ)) := by abel
      _ = z := by rw [hCoeff,add_zero,←add_smul,hSum,one_smul]
  exact hEq ▸ (convex_convexHull ℝ (frontier K))
    (subset_convexHull ℝ (frontier K) hA) (subset_convexHull ℝ (frontier K) hB) hs ht hSum

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- A compact upstairs disk with its actual frontier in the original
geodesically convex domain is wholly contained in that domain. -/
theorem compact_subdomain_of_frontier_subset_convex (K C : Set ℍ)
    (hK : IsCompact K) (hC : GeodesicallyConvex C) (hFront : frontier K ⊆ C) : K ⊆ C := by
  have hOpen : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact Metric.isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hImg : IsCompact (klein '' K) := hK.image continuous_klein
  have hFrontImg : frontier (klein '' K) ⊆ klein '' C := by
    intro z hz
    have hzImg : z ∈ klein '' K := hImg.isClosed.closure_eq ▸ hz.1
    obtain ⟨w,hw,rfl⟩ := hzImg
    refine mem_image_of_mem klein (hFront ⟨subset_closure hw,?_⟩)
    intro hwI
    apply hz.2
    exact interior_maximal (image_mono interior_subset) (hOpen _ isOpen_interior)
      (mem_image_of_mem klein hwI)
  intro z hz
  obtain ⟨w,hw,he⟩ := convexHull_min hFrontImg (convex_klein_image C hC)
    (compact_subset_convexHull_frontier _ hImg (mem_image_of_mem klein hz))
  exact klein_injective he ▸ hw

end WP.V5.Stage1.SupportRelativeCandidate
