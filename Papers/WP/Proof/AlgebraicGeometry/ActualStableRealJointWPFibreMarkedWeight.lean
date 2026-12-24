import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedArea

/-! The upper cotangent norm is independent of coordinates and uniformization. -/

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

namespace AtMark

variable (A : AtMark F) (B : AtMark G) (e : F ≅ G)
    (x : Retained.Chart F 0) (y : Retained.Chart G 0)
    (l : y.U.val ≤ e.inv.iso.hom ⁻¹ᵁ x.U.val) (u : y.valuesˣ)
    (hu : e.inv.iso.hom.appLE _ _ l x.t = y.t * (u : y.values))

local notation "t₀" => A.D.transfer (B.D.along e.inv)

variable (r : unit K₀ ≅ markedCotangent F 0) (s : unit K₀ ≅ markedCotangent G 0)

variable (U V : UniformizesCurves hr)

def weight := Complex.normSq (A.frameValue x r) / (2 * Real.exp (A.logArea hr U))

theorem weight_pos : 0 < A.weight hr x r U :=
  div_pos (Complex.normSq_pos.mpr (A.frame_nonzero x r)) (by positivity)

include l in
theorem weight_refine :
    A.weight hr x r U = Complex.normSq (frameFactor e r s) * B.weight hr y s V := by
  obtain ⟨w, hw⟩ := iso_parameter 0 (free_mark hr F) (free_mark hr G) e x y l
  have ht := (Complex.normSq_pos.mpr (A.transition_regular B e).2).ne'
  rw [weight, weight, A.area_compare hr B e U V, A.frame_change B e x y l w hw r s,
    Complex.normSq_mul, Complex.normSq_mul]
  field_simp

theorem weight_change :
    A.weight hr x r U = Complex.normSq (frameFactor e r s) * B.weight hr y s V := by
  obtain ⟨z, hx, hy⟩ := common_chart 0 e x y
  have he : B.weight hr y s V = B.weight hr z s V :=
    (B.weight_refine hr B (Iso.refl G) y z hy s s V V).trans
      (B.weight_refine hr B (Iso.refl G) z z le_rfl s s V V).symm
  rw [he]
  exact A.weight_refine hr B e x z hx r s U V

end AtMark

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
