import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedChange

/-! The actual marked cotangent transition agrees with the analytic chart derivative. -/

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

omit [Smooth F.prestable.projection] [Smooth G.prestable.projection]

include hu in
theorem parameter_jet :
    deriv (A.D.readOn x.t) 0 =
      deriv (B.D.readOn y.t) 0 * (y.image u : ℂ) * deriv t₀ 0 := by
  let f (w : ℂ) := B.D.readOn y.t w * B.D.readOn u.val w
  have hd := (B.D.analytic_readOn y.t (mem_closedBall_self B.D.pos.le)
    (B.inside y)).differentiableAt
  have hv := (B.D.analytic_readOn u.val (mem_closedBall_self B.D.pos.le)
    (B.inside y)).differentiableAt
  have he : A.D.readOn x.t =ᶠ[𝓝 0] f ∘ t₀ := A.parameter_change B e x y l u hu
  have ht : DifferentiableAt ℂ f (t₀ 0) := by
    rw [(A.moves_center B e).2]
    exact hd.mul hv
  rw [he.deriv_eq, deriv_comp 0 ht (A.transition_regular B e).1.differentiableAt,
    (A.moves_center B e).2]
  change deriv (fun w => B.D.readOn y.t w * B.D.readOn u.val w) 0 * _ = _
  rw [deriv_fun_mul hd hv, (B.parameter y).1, zero_mul, add_zero, B.scale y u]

variable (r : unit K₀ ≅ markedCotangent F 0) (s : unit K₀ ≅ markedCotangent G 0)

def frameFactor := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom 0 ≪≫ s.symm)).val

def frameValue : ℂ := (x.psiUnit r : ℂ) * deriv (A.D.readOn x.t) 0

theorem frame_nonzero : A.frameValue x r ≠ 0 :=
  mul_ne_zero (x.psiUnit r).ne_zero (A.parameter x).2

include hu in
theorem frame_change :
    A.frameValue x r = frameFactor e r s * B.frameValue y s * deriv t₀ 0 := by
  have he : (x.psiUnit r : ℂ) * (y.image u : ℂ) = frameFactor e r s * (y.psiUnit s : ℂ) :=
    congrArg Units.val (psi_iso 0 e x y l u hu r s)
  rw [frameValue, frameValue, A.parameter_jet B e x y l u hu]
  calc
    _ = ((x.psiUnit r : ℂ) * (y.image u : ℂ)) *
      deriv (B.D.readOn y.t) 0 * deriv t₀ 0 := by ring
    _ = _ := by rw [he]; ring

end AtMark

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
