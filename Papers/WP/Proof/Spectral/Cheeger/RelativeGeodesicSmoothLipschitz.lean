import Papers.WP.Proof.Spectral.ActualQuotientPDE
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.BallMetric
import Papers.WP.Proof.Geometry.ActualFiniteCutEvenJointMaps
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening

/-! The literal smooth compact form tests on the complete even double
give globally Lipschitz real tests on the original finite cut. -/

noncomputable section

open Filter Set Metric
open scoped Topology NNReal MatrixGroups UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- A (C^1) upstairs lift is locally Lipschitz for the actual quotient metric.
Small balls are compared to Euclidean coordinates upstairs and projected
isometrically onto full balls downstairs. -/
theorem orbitSurface_locallyLipschitz_of_contDiffOn
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {f : OrbitSurface Γ → ℂ}
    (hf : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet) :
    LocallyLipschitz f := by
  intro p
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  have hopen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hz : (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet := z.im_pos
  obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt (hopen.mem_nhds hz)).exists_lipschitzOnWith
  have ht' : ((↑) : ℍ → ℂ) ⁻¹' t ∈ 𝓝 z :=
    UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds ht
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp ht'
  obtain ⟨b, hb, hisom⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  let C : ℝ≥0 := ⟨z.im * Real.exp (3 * r), by positivity⟩
  have hcoe : LipschitzOnWith C ((↑) : ℍ → ℂ) (ball z r) :=
    WP.V5.Stage1.HyperbolicH1.coe_lipschitzOn_ball z r
  refine ⟨K * C, ball (OrbitSurface.projection Γ z) r, ball_mem_nhds _ hr, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [← OrbitSurface.image_ball_projection Γ] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  have xe : (x' : ℂ) ∈ t := hsub (ball_subset_ball (min_le_left a b) hx')
  have ye : (y' : ℂ) ∈ t := hsub (ball_subset_ball (min_le_left a b) hy')
  have hdist := hisom.dist_eq
    ⟨x', ball_subset_ball (min_le_right a b) hx'⟩
    ⟨y', ball_subset_ball (min_le_right a b) hy'⟩
  change dist (OrbitSurface.projection Γ x') (OrbitSurface.projection Γ y') = dist x' y'
    at hdist
  rw [hdist]
  calc
    dist (f (OrbitSurface.projection Γ x')) (f (OrbitSurface.projection Γ y')) ≤
        (K : ℝ) * dist (x' : ℂ) (y' : ℂ) := by
      have hlift (p : ℍ) :
          ActualPDE.zeroExtendedLift Γ f (p : ℂ) = f (OrbitSurface.projection Γ p) := by
        unfold ActualPDE.zeroExtendedLift
        rw [dif_pos p.coe_im_pos]
      simpa only [hlift] using hK.dist_le_mul _ xe _ ye
    _ ≤ (K : ℝ) * ((C : ℝ) * dist x' y') :=
      mul_le_mul_of_nonneg_left (hcoe.dist_le_mul _ hx' _ hy') K.coe_nonneg
    _ = ↑(K * C) * dist x' y' := by rw [NNReal.coe_mul, mul_assoc]

/-- Compact support promotes local Lipschitz continuity to a single global
Lipschitz bound on a proper metric space. -/
private theorem compactSupport_lipschitz_of_local {X V : Type*} [MetricSpace X]
    [ProperSpace X] [NormedAddCommGroup V] {f : X → V}
    (hf : HasCompactSupport f) (hloc : LocallyLipschitz f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  let s := cthickening 1 (tsupport f)
  have hs : IsCompact s := hf.cthickening
  obtain ⟨K, hK⟩ := hloc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  obtain ⟨M, hM⟩ := hf.exists_bound_of_continuous hloc.continuous
  let B : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let L := max K B
  have hsame (x : X) (hx : x ∈ tsupport f) (y : X) :
      dist (f x) (f y) ≤ (L : ℝ) * dist x y := by
    by_cases hy : y ∈ s
    · exact (hK.dist_le_mul x (self_subset_cthickening _ hx) y hy).trans
        (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ L from le_max_left K B) dist_nonneg)
    · have hys : y ∉ tsupport f := fun hy' => hy (self_subset_cthickening _ hy')
      have hd : 1 ≤ dist x y := by
        apply le_of_not_ge
        intro h
        exact hy (mem_cthickening_of_dist_le y x 1 _ hx (by simpa only [dist_comm] using h))
      rw [image_eq_zero_of_notMem_tsupport hys, dist_zero_right]
      calc
        ‖f x‖ ≤ (B : ℝ) := (hM x).trans (le_max_left _ _)
        _ ≤ (L : ℝ) := le_max_right K B
        _ ≤ (L : ℝ) * dist x y := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hd L.coe_nonneg
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hsame x hx y
  by_cases hy : y ∈ tsupport f
  · simpa only [dist_comm] using hsame y hy x
  rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, dist_self]
  positivity

/-- Genuine compact (C^1) tests on the actual complete quotient are
globally Lipschitz for the hyperbolic quotient distance. -/
theorem orbitSurface_lipschitz_of_contDiffOn_compactSupport
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {f : OrbitSurface Γ → ℂ}
    (hf : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet)
    (hcomp : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f :=
  compactSupport_lipschitz_of_local hcomp (orbitSurface_locallyLipschitz_of_contDiffOn Γ hf)

section FiniteCut

open PrimitiveAxisBridge FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "ι" => finiteCutEvenIncludePoint Δ hf F hs hd z hz

/-- Both real scalar tests obtained by restricting an actual compact
smooth double test are globally Lipschitz on the original finite cut. -/
theorem finiteCutEven_real_imag_restrictions_lipschitz :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (f : OrbitSurface E → ℂ),
      ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift E f) ActualPDE.upperHalfPlaneSet →
      HasCompactSupport f →
      ∃ K : ℝ≥0, LipschitzWith K (fun x => (f (ι x)).re) ∧
        LipschitzWith K (fun x => (f (ι x)).im) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro f hf' hcomp
  obtain ⟨K, hK⟩ := orbitSurface_lipschitz_of_contDiffOn_compactSupport E hf' hcomp
  have hP : LipschitzWith K (f ∘ ι) := by
    simpa only [mul_one] using hK.comp
      (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).lipschitzWith
  refine ⟨K, LipschitzWith.of_dist_le_mul ?_, LipschitzWith.of_dist_le_mul ?_⟩
  · intro x y
    apply le_trans _ (hP.dist_le_mul x y)
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · intro x y
    apply le_trans _ (hP.dist_le_mul x y)
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _

end FiniteCut

end WP.Spectral.RelativeGeodesic
