import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralEndCutoffPeriodization
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMarkedCutoffDistance
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! On the retained original core the pinching and pinched ordinary
model use one continuously periodized squared signed-area cutoff. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FunnelWaistBorel

/-- The retained-side marked observer in jointly continuous distance
coordinates. The additional factor is identically one on its physical
primitive support and makes the group maximum locally finite. -/
def literalMarkedSquaredDisplacementProfile (A B D : ℝ) (p : ℝ≥0 × ℝ) : ℝ≥0 :=
  Real.toNNReal ((physicalEndExteriorCutoff (-A) (-B) (-(literalMarkedAreaOfDisplacement p.1 p.2)) *
    physicalEndExteriorCutoff (-(D+1)) (-D) (-p.2))^2)

theorem continuous_literalMarkedSquaredDisplacementProfile (A B D : ℝ) :
    Continuous (literalMarkedSquaredDisplacementProfile A B D) :=
  continuous_real_toNNReal.comp (((
    (physical_end_cutoffs_contDiff (-A) (-B)).1.continuous.comp
      continuous_literalMarkedAreaOfDisplacement.neg).mul
    ((physical_end_cutoffs_contDiff (-(D+1)) (-D)).1.continuous.comp continuous_snd.neg)).pow 2)

/-- The actual marked end on the retained core has a jointly continuous
squared continuation to all local lifts. Outside the retained core the
compact multiplier can use its real zero directly. -/
theorem exists_literal_marked_squared_cutoff_continuation
    (S : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K) (g : FreeGroup Bool)
    (C V : ℝ≥0 → Set ℍ) (χ : (s : ℝ≥0) → OrbitSurface (sourceGroup s) → ℝ)
    (A B D : ℝ) (hD : 0 ≤ D)
    (hInv : ∀ s ∈ S, ∀ a : sourceGroup s, ∀ x ∈ C s, a • x ∈ C s)
    (hCut : ∀ s ∈ S, ∀ x ∈ C s, x ∈ V s →
      χ s (OrbitSurface.projection (sourceGroup s) x) =
        physicalEndExteriorCutoff (-A) (-B)
          (-(literalMarkedAreaOfDisplacement s (dist x (wordMatrix (s : ℝ) g • x)))))
    (hOffLift : ∀ s ∈ S, ∀ x ∈ C s, x ∉ V s →
      physicalEndExteriorCutoff (-A) (-B)
        (-(literalMarkedAreaOfDisplacement s (dist x (wordMatrix (s : ℝ) g • x)))) = 0)
    (hBand : ∀ s ∈ S, ∀ x ∈ C s,
      physicalEndExteriorCutoff (-A) (-B)
        (-(literalMarkedAreaOfDisplacement s (dist x (wordMatrix (s : ℝ) g • x)))) ≠ 0 →
      dist x (wordMatrix (s : ℝ) g • x) ≤ D)
    (hOff : ∀ s ∈ S, ∀ q ∉ OrbitSurface.projection (sourceGroup s) '' V s, χ s q = 0) :
    ∃ M : ℝ≥0 × ℍ → ℝ, ContinuousOn M (univ ×ˢ K) ∧ (∀ p, 0 ≤ M p) ∧
      ∀ s ∈ S, ∀ x ∈ C s, M (s,x) = (χ s (OrbitSurface.projection (sourceGroup s) x))^2 := by
  let f := literalMarkedSquaredDisplacementProfile A B D
  let F (p : (ℝ≥0 × ℍ) × ℝ) := f (p.1.1,p.2)
  have hF : Continuous F := (continuous_literalMarkedSquaredDisplacementProfile A B D).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hL : -(D+1) < -D := by linarith
  have h0 (p : (ℝ≥0 × ℍ) × ℝ) (h : D+1 < p.2) : F p = 0 := by
    have hw := (physical_end_cutoffs_left hL (by linarith only [h] : -p.2 ≤ -(D+1))).1
    simp only [F,f,literalMarkedSquaredDisplacementProfile,hw,mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0),Real.toNNReal_zero]
  let M (p : ℝ≥0 × ℍ) : ℝ := literalDisplacementCutoff g F p
  refine ⟨M,NNReal.continuous_coe.comp_continuousOn
    (continuousOn_literal_displacement_cutoff g F hF (D+1) (by linarith) (fun p d hd => h0 (p,d) hd) K hK),
    (fun p => (literalDisplacementCutoff g F p).property),?_⟩
  intro s hs x hx
  let A₀ := wordMatrix (s : ℝ) g
  let χ₂ (q : OrbitSurface (sourceGroup s)) := Real.toNNReal ((χ s q)^2)
  have hFread (y : ℍ) (hy : y ∈ C s) : f (s,dist y (A₀ • y)) =
      Real.toNNReal ((physicalEndExteriorCutoff (-A) (-B)
        (-(literalMarkedAreaOfDisplacement s (dist y (A₀ • y)))))^2) := by
    let a := literalMarkedAreaOfDisplacement s (dist y (A₀ • y))
    change ((physicalEndExteriorCutoff (-A) (-B) (-a) *
      physicalEndExteriorCutoff (-(D+1)) (-D) (-dist y (A₀ • y)))^2).toNNReal = _
    change _ = ((physicalEndExteriorCutoff (-A) (-B) (-a))^2).toNNReal
    by_cases h : physicalEndExteriorCutoff (-A) (-B) (-a) = 0
    · rw [h,zero_mul]
    · have hd : dist y (A₀ • y) ≤ D := hBand s hs y hy h
      rw [(physical_end_cutoffs_right hL (neg_le_neg hd)).1,mul_one]
  have h := literal_end_cutoff_projection_periodization s g (C s) (V s) f χ₂
    (hInv s hs) (by
      intro y hy hV
      rw [hFread y hy]
      simp only [χ₂,hCut s hs y hy hV]
      rfl) (by
      intro y hy hV
      rw [hFread y hy]
      have hZero : physicalEndExteriorCutoff (-A) (-B)
          (-(literalMarkedAreaOfDisplacement s (dist y (A₀ • y)))) = 0 := hOffLift s hs y hy hV
      simp only [hZero,zero_pow (by decide : (2 : ℕ) ≠ 0),Real.toNNReal_zero])
    (by intro q hq; simp only [χ₂,hOff s hs q hq,zero_pow (by decide : (2 : ℕ) ≠ 0),Real.toNNReal_zero]) x hx
  change ((literalDisplacementCutoff g F (s,x) : ℝ≥0) : ℝ) = _
  rw [show literalDisplacementCutoff g F (s,x) = χ₂ (OrbitSurface.projection (sourceGroup s) x) from h]
  exact Real.coe_toNNReal _ (sq_nonneg _)

end WP.V5.Spectral.SchulzeExact
