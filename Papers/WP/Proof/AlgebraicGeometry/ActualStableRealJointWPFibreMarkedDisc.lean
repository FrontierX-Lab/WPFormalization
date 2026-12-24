import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedIsoNormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedIsoParameter

/-! Cartier parameters at the new mark on the actual smooth retained curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface

include hr in
variable (F) in
theorem free_mark : HasFiniteGeometricAutomorphisms (Relative.retained F 0) := by
  exact Submersion.selected hr ⟨K₀, inferInstance, 𝟙 _, F⟩ inferInstance

structure AtMark (F : StableMarkedCurveFamily K₀ g (n + 1)) where
  D : Disk F.prestable.projection
  center : D.point 0 = F.prestable.marks 0

variable (F) in
def atMarkDisc : AtMark F := by
  have h := free_mark hr F
  let A := kept F 0 h
  let _ : Smooth A.prestable.projection := ‹Smooth F.prestable.projection›
  have hD := Patch.exists_at hr (Drop.forget hr) A (Collision.dimension_succ hr)
    (atlas hr) (atlas (Collision.stable_succ hr))
    ⟨F.prestable.marks 0, F.prestable.section_eq 0⟩
  exact ⟨hD.choose.disk, hD.choose_spec⟩

namespace AtMark
variable (A : AtMark F) (x : Retained.Chart F 0)

omit [Smooth F.prestable.projection] in
theorem inside : ⊤ ≤ A.D.point 0 ⁻¹ᵁ x.U.val := by
  rw [A.center]
  exact x.contains.ge

omit [Smooth F.prestable.projection] in
theorem parameter : A.D.readOn x.t 0 = 0 ∧ deriv (A.D.readOn x.t) 0 ≠ 0 := by
  let _ : IsAffine x.U.val := x.U.property
  refine Pieces.Moving.Evaluation.simple A.D (A.inside x) x.t ?_
  suffices ∀ h : ⊤ ≤ A.D.point 0 ⁻¹ᵁ x.U.val,
      RingHom.ker (actualMarkedOpenEvaluation (A.D.point 0) _ h) = Ideal.span {x.t}
    from this (A.inside x)
  rw [A.center]
  exact fun _ => x.kernel

omit [Smooth F.prestable.projection] in
theorem scale (u : x.valuesˣ) : A.D.readOn u.val 0 = (x.image u : ℂ) := by
  rw [A.D.readOn_eq _ (A.inside x)]
  suffices ∀ h : ⊤ ≤ A.D.point 0 ⁻¹ᵁ x.U.val,
      actualMarkedOpenEvaluation (A.D.point 0) _ h u.val = (x.image u : ℂ)
    from this (A.inside x)
  rw [A.center]
  exact fun _ => rfl

end AtMark

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
