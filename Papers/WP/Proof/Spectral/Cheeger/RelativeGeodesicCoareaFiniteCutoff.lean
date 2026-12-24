import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaCuspLift
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaLocalH1
import Papers.WP.Proof.Geometry.ActualFiniteCutCompactCore
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface

/-! Compactly supported cusp cutoffs on the actual finite cut, applied to
the actual full-H¹ Neumann form of M.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set _root_.Topology
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicCusps

private def orbitCuspLowBand (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) (c : ParabolicCuspClass Γ)
    (b : ℝ) : Set (OrbitSurface Γ) :=
  (fun r => (orbitCuspTailChart Γ e he hequarter c r).val) '' {r | r.2.val ≤ b}

private theorem isCompact_orbitCuspLowBand
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) (c : ParabolicCuspClass Γ) (b : ℝ) :
    IsCompact (orbitCuspLowBand Γ e he hequarter c b) := by
  let a := cuspCutHeight (cuspClassShift Γ c) e
  let q := cuspClassShift Γ c
  let : CompactSpace (AddCircle q) :=
    compactSpace_addCircle_of_ne_zero q (cuspClassShift_ne_zero Γ c)
  have hpre : IsCompact (Subtype.val ⁻¹' Icc a b : Set (Ici a)) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have heq : (univ ×ˢ (Subtype.val ⁻¹' Icc a b) : Set (AddCircle q × Ici a)) =
      {r | r.2.val ≤ b} := by
    ext r
    exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, r.2.property, h⟩⟩
  unfold orbitCuspLowBand
  rw [← heq]
  exact (isCompact_univ.prod hpre).image
    (continuous_subtype_val.comp (orbitCuspTailChart Γ e he hequarter c).continuous)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "he" => finiteCutCoreDepth_pos Δ F z hz
local notation "heq" => finiteCutCoreDepth_lt_quarter Δ F z hz

private theorem weighted_cutoff_square_le (u g : ℂ) (y q d : ℝ) (hy : 0 < y)
    (hq : |q| ≤ 1) (hd : |y * d| ≤ 1) :
    y ^ 2 * ‖g * (q : ℂ) + u * (d : ℂ)‖ ^ 2 ≤ 2 * (‖(y : ℂ) * g‖ ^ 2 + ‖u‖ ^ 2) := by
  rw [show y ^ 2 * ‖g * (q : ℂ) + u * (d : ℂ)‖ ^ 2 =
      ‖(y : ℂ) * g * (q : ℂ) + u * ((y * d : ℝ) : ℂ)‖ ^ 2 by
    rw [show (y : ℂ) * g * (q : ℂ) + u * ((y * d : ℝ) : ℂ) =
        (y : ℂ) * (g * (q : ℂ) + u * (d : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, mul_pow]]
  have h₁ : ‖(y : ℂ) * g * (q : ℂ)‖ ≤ ‖(y : ℂ) * g‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (norm_nonneg ((y : ℂ) * g))
  have h₂ : ‖u * ((y * d : ℝ) : ℂ)‖ ≤ ‖u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (norm_nonneg u)
  calc
    _ ≤ (‖(y : ℂ) * g‖ + ‖u‖) ^ 2 := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ _ := by nlinarith [sq_nonneg (‖(y : ℂ) * g‖ - ‖u‖)]

include hf hs hd

theorem finiteCut_cuspCutoff_hasCompactSupport (w : ℝ) (hw : 0 < w) (n : ℕ) :
    HasCompactSupport (fun x : Space Γ C => orbitCuspCutoff Γ e he heq w n x.val) := by
  let : Finite (ParabolicCuspClass Γ) := finite_finiteCutCuspClasses Δ F z hz hf
  let K := finiteCutCompactCore Δ F z hz
  let B (c : ParabolicCuspClass Γ) :=
    orbitCuspLowBand Γ e he heq c (orbitCuspCutoffHeight Γ e c n + w)
  have hB (c : ParabolicCuspClass Γ) : IsCompact (B c) :=
    isCompact_orbitCuspLowBand Γ e he heq c _
  have hClosedEmbedding : IsClosedEmbedding (Subtype.val : Space Γ C → OrbitSurface Γ) :=
    (imageDomain_closed Γ C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z)).isClosedEmbedding_subtypeVal
  have hcompact : IsCompact (K ∪ ⋃ c, Subtype.val ⁻¹' B c) :=
    (finiteCutCompactCore_compact Δ F z hz hf hs hd).union
      (isCompact_iUnion fun c => hClosedEmbedding.isCompact_preimage (hB c))
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hcompact.isClosed
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  right
  have hcusp : x ∈ (finiteCutCompactCore Δ F z hz)ᶜ := hxK
  rw [finiteCutCompactCore_cusp_complement Δ F z hz] at hcusp
  obtain ⟨c, hc⟩ := mem_iUnion.mp hcusp
  change x.val ∈ cuspClassRegionAt Γ e c at hc
  let r := (orbitCuspTailChart Γ e he heq c).symm ⟨x.val, subset_closure hc⟩
  apply mem_iUnion.mpr
  refine ⟨c, r, ?_, congrArg Subtype.val ((orbitCuspTailChart Γ e he heq c).apply_symm_apply _)⟩
  change r.2.val ≤ orbitCuspCutoffHeight Γ e c n + w
  by_contra! hhigh
  apply hx
  change orbitCuspCutoff Γ e he heq w n x.val = 0
  rw [orbitCuspCutoff_of_mem Γ e he heq w n c x.val hc, orbitCuspCutoffInTail]
  apply cuspLogCutoff_eq_zero hw
  change _ ≤ Real.log (Real.exp r.2.val)
  simpa only [Real.log_exp] using hhigh.le

/-- Compactly supported truncations converge in both mass and actual
hyperbolic gradient energy on the original finite cut. Their gradients obey
the original distributional Neumann definition. -/
theorem actual_finiteCut_neumann_compact_cutoff_approximation
    {f : Space Γ C → ℂ} (hfL2 : MemLp f 2 (canonicalArea Γ C)) {gx gy : Plane → ℂ}
    (hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (hfinite : domainGradientEnergy Γ C gx gy ≠ ⊤) :
    ∃ (Fseq : ℕ → Space Γ C → ℂ) (Gx Gy : ℕ → Plane → ℂ),
      (∀ n, HasCompactSupport (Fseq n) ∧ MemLp (Fseq n) 2 (canonicalArea Γ C) ∧
        WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (Fseq n)) (Gx n) (Gy n) ∧
        domainGradientEnergy Γ C (Gx n) (Gy n) ≠ ⊤) ∧
      Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖Fseq n x - f x‖ ^ 2) ∂canonicalArea Γ C)
        atTop (𝓝 0) ∧
      Tendsto (fun n => domainGradientEnergy Γ C (Gx n - gx) (Gy n - gy)) atTop (𝓝 0) := by
  let : Finite (ParabolicCuspClass Γ) := finite_finiteCutCuspClasses Δ F z hz hf
  obtain ⟨w, hw, hframe⟩ := exists_framedCuspLogCutoff_width
  let χ (n : ℕ) (x : Space Γ C) := orbitCuspCutoff Γ e he heq w n x.val
  let q := orbitCuspCutoffLift Γ e he heq w
  have hχ n : Measurable (χ n) :=
    ((continuous_orbitCuspCutoff Γ e he heq w hw n).comp continuous_subtype_val).measurable
  have hχbounds n (x : Space Γ C) : χ n x ∈ Icc (0 : ℝ) 1 :=
    orbitCuspCutoff_bounds Γ e he heq w n x.val
  have hq n : ContDiffOn ℝ (⊤ : ℕ∞) (q n) (planeInterior C) :=
    (orbitCuspCutoffLift_contDiffOn Γ e he heq w hw n).mono (fun _ hp => hp.choose)
  have hlift n p (hp : p ∈ planeInterior C) (hpos : 0 < p.2) :
      q n p = χ n (projection Γ C (basePoint C hI) ⟨⟨p.1, p.2⟩, hpos⟩) := by
    have hC : (⟨⟨p.1, p.2⟩, hpos⟩ : ℍ) ∈ C := interior_subset hp.choose_spec
    simp only [q, orbitCuspCutoffLift, dite_eq_left hpos, χ, projection_val_of_mem Γ C _ _ hC]
  have hbound n (p : ℍ) : q n (p.re, p.im) ∈ Icc (0 : ℝ) 1 ∧
      |p.im * testX (q n) (p.re, p.im)| ≤ 1 ∧ |p.im * testY (q n) (p.re, p.im)| ≤ 1 := by
    have hb := orbitCuspCutoffLift_energy_le Γ e he heq w hw hframe n p
    refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · change orbitCuspCutoffLift Γ e he heq w n (p.re, p.im) ∈ Icc (0 : ℝ) 1
      rw [orbitCuspCutoffLift_coords]
      exact orbitCuspCutoff_bounds Γ e he heq w n _
    · nlinarith [sq_nonneg (p.im * testY (q n) (p.re, p.im)),
        sq_nonneg (p.im * testX (q n) (p.re, p.im) + 1)]
    · nlinarith [sq_nonneg (p.im * testY (q n) (p.re, p.im)),
        sq_nonneg (p.im * testX (q n) (p.re, p.im) - 1)]
    · nlinarith [sq_nonneg (p.im * testX (q n) (p.re, p.im)),
        sq_nonneg (p.im * testY (q n) (p.re, p.im) + 1)]
    · nlinarith [sq_nonneg (p.im * testX (q n) (p.re, p.im)),
        sq_nonneg (p.im * testY (q n) (p.re, p.im) - 1)]
  obtain ⟨hweak, hmass, hgrad⟩ := actual_domain_weak_h1_local_cutoff_convergence Γ C hI
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) hfL2 hg hfinite χ hχ q hq hlift
    (fun n => Eventually.of_forall (hχbounds n))
    (Eventually.of_forall fun x => orbitCuspCutoff_eventually_one Γ e he heq w hw x.val)
    (fun n => Eventually.of_forall (hbound n))
    (Eventually.of_forall fun p => orbitCuspCutoffLift_eventually_one Γ e he heq w hw p)
  refine ⟨_, _, _, fun n => ⟨?_, ?_, hweak n, ?_⟩, hmass, hgrad⟩
  · exact ((finiteCut_cuspCutoff_hasCompactSupport Δ hf F hs hd z hz w hw n).comp_left
      Complex.ofReal_zero).mul_left
  · apply hfL2.norm.mono' (hfL2.aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp (hχ n)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖f x * (χ n x : ℂ)‖ ≤ ‖f x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχbounds n x).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hχbounds n x).2 (norm_nonneg (f x))
  · let u (p : ℍ) := domainPlaneLift Γ C hI f (p.re, p.im)
    let W (g : Plane → ℂ) (p : ℍ) := (p.im : ℂ) * g (p.re, p.im)
    let B (p : ℍ) := 2 * ((‖W gx p‖ ^ 2 + ‖u p‖ ^ 2) + (‖W gy p‖ ^ 2 + ‖u p‖ ^ 2))
    have hu := domain_planeLift_memLp Γ C hI (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) hfL2
    obtain ⟨hx, hy⟩ := domain_weak_gradient_coordinates_memLp Γ C hI (pieceDomain_closed Δ F z)
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) hg hfinite
    have hB : Integrable B (volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)) := by
      have hu2 := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
      have hx2 := hx.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
      have hy2 := hy.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
      exact ((hx2.add hu2).add (hy2.add hu2)).const_mul 2
    apply ne_top_of_le_ne_top ((lintegral_ofReal_ne_top_iff_integrable hB.aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity)).mpr hB)
    apply lintegral_mono
    intro p
    obtain ⟨hq', hx', hy'⟩ := hbound n p
    have ha : |q n (p.re, p.im)| ≤ 1 := by
      rw [abs_of_nonneg hq'.1]
      exact hq'.2
    have h₁ := weighted_cutoff_square_le (u p) (gx (p.re, p.im)) p.im _ _ p.im_pos ha hx'
    have h₂ := weighted_cutoff_square_le (u p) (gy (p.re, p.im)) p.im _ _ p.im_pos ha hy'
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B, W]
    rw [mul_add]
    linarith

end WP.Spectral.RelativeGeodesic
