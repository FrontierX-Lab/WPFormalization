import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningDevelopedRegions
import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.Area

/-! Ordinary triangle area is concentrated on the actual open triangle. -/
noncomputable section
open MeasureTheory Set
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.GraftDeterministic
open WP.V5.Brownian.BC.Geometry OpeningHead CyclicReroot WP.Geometry.HyperbolicGaussBonnet

theorem mem_developedTriangleInterior (z : ℍ) :
    z ∈ developedTriangleInterior ↔ 0 < z.re ∧ z.re < 1 ∧ z.re < z.re ^ 2 + z.im ^ 2 := by
  constructor
  · intro h
    exact ⟨by simpa using (developedInterior_description 2 z).mp (h 2),
      by simpa using (developedInterior_description 1 z).mp (h 1),
      by simpa using (developedInterior_description 0 z).mp (h 0)⟩
  · intro h j
    apply (developedInterior_description j z).mpr
    fin_cases j
    · simpa using h.2.2
    · simpa using h.2.1
    · simpa using h.1

theorem developedTriangleInterior_subset : developedTriangleInterior ⊆ triangleRegion := by
  intro z hz
  obtain ⟨h₀,h₁,h₂⟩ := (mem_developedTriangleInterior z).mp hz
  rw [triangleRegion_iff, Complex.normSq_apply]
  exact ⟨h₀.le,h₁.le,by simpa only [UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,pow_two] using h₂.le⟩

theorem triangleRegion_ae_eq_developedInterior :
    triangleRegion =ᵐ[volume] developedTriangleInterior := by
  have hEq : semiIdealTriangle (1/2) (1/2) 0 Real.pi = developedTriangleInterior := by
    ext z
    rw [mem_developedTriangleInterior]
    norm_num [semiIdealTriangle]
    intro h₀ h₁
    constructor <;> intro h <;> nlinarith only [h]
  rw [←hEq]
  exact closedSemiIdealTriangle_ae_eq _ _ _ _ (by norm_num)

theorem triangleArea_coe_map_interior : triangleArea.map (Subtype.val : Triangle → ℍ) =
    volume.restrict developedTriangleInterior := by
  rw [triangleArea_coe_map,Measure.restrict_congr_set triangleRegion_ae_eq_developedInterior]

end WP.V5.Brownian.BC.GraftDeterministic
