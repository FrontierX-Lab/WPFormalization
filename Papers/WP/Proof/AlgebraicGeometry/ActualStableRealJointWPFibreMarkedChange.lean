import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedDisc

/-! An isomorphism of marked curves changes Cartier parameters by the actual transition unit. -/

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

theorem moves_center : 0 ∈ A.D.overlap (B.D.along e.inv) ∧ t₀ 0 = 0 := by
  have he : A.D.point 0 = (B.D.along e.inv).point 0 := by
    rw [Disk.along_point, A.center, B.center, e.inv.marks]
  have h₁ := mem_ball_self (x := (0 : ℂ)) A.D.pos
  have h₂ := mem_ball_self (x := (0 : ℂ)) (B.D.along e.inv).pos
  exact ⟨⟨h₁, 0, h₂, he⟩, A.D.transfer_eq _ h₁ h₂ he⟩

theorem transition_regular : AnalyticAt ℂ t₀ 0 ∧ deriv t₀ 0 ≠ 0 :=
  ⟨A.D.transfer_analytic _ (A.moves_center B e).1, disk_deriv _ _ (A.moves_center B e).1⟩

theorem evaluate_over {w v : ℂ} (he : A.D.point w = B.D.point v ≫ e.inv.iso.hom)
    (hv : ⊤ ≤ B.D.point v ⁻¹ᵁ y.U.val) :
    A.D.readOn x.t w = actualMarkedOpenEvaluation (B.D.point v) y.U.val hv
      (e.inv.iso.hom.appLE _ _ l x.t) := by
  have hw : ⊤ ≤ A.D.point w ⁻¹ᵁ x.U.val := by
    rw [he]
    exact hv.trans ((B.D.point v).preimage_mono l)
  rw [A.D.readOn_eq _ hw]
  suffices ∀ h : ⊤ ≤ A.D.point w ⁻¹ᵁ x.U.val,
      actualMarkedOpenEvaluation (A.D.point w) x.U.val h x.t =
      actualMarkedOpenEvaluation (B.D.point v) y.U.val hv (e.inv.iso.hom.appLE _ _ l x.t)
    from this hw
  rw [he]
  intro h
  have hp : e.inv.iso.hom.appLE _ _ l ≫ (B.D.point v).appLE _ _ hv =
      (B.D.point v ≫ e.inv.iso.hom).appLE _ _ h := by rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (ConcreteCategory.congr_hom hp.symm x.t)

include hu in
theorem parameter_change :
    A.D.readOn x.t =ᶠ[𝓝 0] fun w => B.D.readOn y.t (t₀ w) * B.D.readOn u.val (t₀ w) := by
  have hd := (A.transition_regular B e).1.continuousAt.tendsto
  rw [(A.moves_center B e).2] at hd
  filter_upwards [(A.D.overlap_open _).eventually_mem (A.moves_center B e).1,
    hd.eventually (B.D.on_open (mem_closedBall_self B.D.pos.le) (B.inside y))] with w hw hv
  have he := (A.D.moves (B.D.along e.inv) hw).2
  rw [Disk.along_point] at he
  rw [A.evaluate_over B e x y l he hv, hu, map_mul, B.D.readOn_eq y.t hv, B.D.readOn_eq u.val hv]

end AtMark

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
