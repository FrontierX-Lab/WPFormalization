import Papers.WP.Proof.Analysis.Cohomology.DifferentialAlgebra

/-! The already constructed genuine degree-two de Rham quotient embeds in the
actual even cup-product ring. No independent replacement of its classes occurs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ProjectiveDeRham Cohomology.ParityDifferential

/-- An actual two-form, viewed as a closed even total form. -/
def twoCycle (w : atlasForms 2) : projectiveDGA.evenCycles :=
  ⟨(0, 0, w), by
    constructor
    · change (0, atlasDifferential 0 0, atlasDifferential 1 0) = (0, 0, 0)
      simp only [map_zero]
    · change (0, -(0 : atlasForms 1), w) = (0, 0, w)
      rw [neg_zero]⟩

def twoCycleLinear : atlasForms 2 →ₗ[ℝ] projectiveDGA.evenCycles where
  toFun := twoCycle
  map_add' a b := by
    apply Subtype.ext
    change (0, 0, a + b) = (0 + 0, 0 + 0, a + b)
    simp only [zero_add]
  map_smul' r a := by
    apply Subtype.ext
    change (0, 0, r • a) = (r • 0, r • 0, r • a)
    simp only [smul_zero]

/-- Degree-two class inside the actual even cohomology ring. -/
def evenTwoClass : atlasForms 2 →ₗ[ℝ] ProjectiveEvenCohomology :=
  projectiveDGA.evenClassMap.toLinearMap.comp twoCycleLinear

theorem evenTwoClass_eq_zero_iff (w : atlasForms 2) :
    evenTwoClass w = 0 ↔ ∃ a : atlasForms 1, atlasDifferential 1 a = w := by
  change Ideal.Quotient.mk projectiveDGA.evenBoundaries (twoCycle w) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change (∃ a : TotalForm, totalDifferential a = (0, 0, w)) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.2.1, congrArg (fun x : TotalForm => x.2.2) ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨(0, a, 0), ?_⟩
    change (0, atlasDifferential 0 0, atlasDifferential 1 a) = (0, 0, w)
    rw [map_zero, ha]

/-- The same genuine degree-two quotient maps into the full even ring. -/
def twoClassInclusion : ProjectiveH2 →ₗ[ℝ] ProjectiveEvenCohomology :=
  exactTwoForms.liftQ evenTwoClass (by
    rintro w ⟨a, rfl⟩
    exact (evenTwoClass_eq_zero_iff _).mpr ⟨a, rfl⟩)

@[simp] theorem twoClassInclusion_twoClass (w : atlasForms 2) :
    twoClassInclusion (twoClass w) = evenTwoClass w := rfl

theorem twoClassInclusion_injective : Function.Injective twoClassInclusion := by
  have hz : ∀ x : ProjectiveH2, twoClassInclusion x = 0 → x = 0 := by
    intro x hx
    obtain ⟨w, rfl⟩ := exactTwoForms.mkQ_surjective x
    exact (twoClass_eq_zero_iff w).mpr ((evenTwoClass_eq_zero_iff w).mp hx)
  intro x y h
  exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, h, sub_self]))

/-- Top-degree products vanish because the underlying actual surface has real
dimension two; the one-form product in the ring remains the genuine wedge. -/
theorem evenTwoClass_mul (w v : atlasForms 2) : evenTwoClass w * evenTwoClass v = 0 := by
  change projectiveDGA.evenClassMap (twoCycle w) * projectiveDGA.evenClassMap (twoCycle v) = 0
  rw [← map_mul]
  have he : twoCycle w * twoCycle v = 0 := by
    apply Subtype.ext
    change (scalarProduct 0 0,
      scalarProduct 0 0 + scalarProduct 0 0,
      scalarProduct 0 v + scalarProduct 0 w + wedgeOne 0 0) = (0, 0, 0)
    simp only [zero_scalarProduct, zero_add]
    congr 2
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext z
    apply ContinuousAlternatingMap.ext
    intro t
    simp [wedgeOne_apply]
  rw [he, map_zero]

end WP.Geometry.ProjectiveWedge
