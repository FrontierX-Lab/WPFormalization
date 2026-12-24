import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormLift

/-! The old-family readout is locally biholomorphic in every actual patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation Surface.Realizable

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "F" => forget hr
local notation "P₀" => domains hr
local notation "Q" => source hr
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "W" => Model (WP.dimension g n)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" => LocalChart.point (FramedChart.coordinates (P₀ idx))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)
local notation "G" j:max => spinImage hr hx S j
local notation "H" j:max => Patch.familyPoint (S.patch j) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "o₁" => LocalChart.point (FramedChart.coordinates (Q i))
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "π₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst (π₁) (o₁ x)

variable {J : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ} {w : ℂ}

def spinOldRead (c : Point T → W × ℂ) (z : ℂ) : ℂ := (c ((G k) (x, z))).2

local notation "X" j:max => spinOldRead hr hx S j c

set_option maxHeartbeats 850000 in
-- Read the contracted total-space plot and differentiate it along a fibre.
theorem spin_old_read (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hc : H₀ J c (m₀ x, w)) (he : (G k) (x, z) = J (m₀ x, w)) :
    AnalyticAt ℂ (X k) z ∧ (X k) z = w ∧ deriv (X k) z ≠ 0 ∧
      ∀ᶠ u in 𝓝 z, (G k) (x, u) = J (m₀ x,(X k) u) := by
  have hh := narrowed_germ hr hx (genuine h₀ S k hz).self_of_nhds
  obtain ⟨ha,hb,hp⟩ := (F).image_germ i hh hc he
  let _ : Smooth ((Q).curve i x).prestable.projection :=
    inferInstanceAs (Smooth (Y).prestable.projection)
  have hd := (F).image_deriv i hh hc he
  have hm : Tendsto (fun u : ℂ => (x, u)) (𝓝 z) (𝓝 (x, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨(analyticAt_snd.comp ha).comp (analyticAt_const.prod analyticAt_id),
    congrArg Prod.snd hb,hd,?_⟩
  filter_upwards [hm.eventually hp] with u hu
  exact hu.1.symm.trans (congrArg J (Prod.ext hu.2 rfl))

variable (l : Fin S.size) {u : ℂ}
local notation "χ₄" => S.familyCover R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "δ" => Relative.Change.coord (T₄)

set_option maxHeartbeats 850000 in
-- Injectivity of the contraction identifies points before passing to the disk transition.
theorem spin_old_overlap (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hu : u ∈ ball (0 : ℂ) (S.disk l).small.r) (he : (G k) (x, z) = (G l) (x, u)) :
    z ∈ (δ).source ∧ (δ) z = u ∧ (S.disk k).point z = (S.disk l).point u := by
  have hk := (narrowed_germ hr hx (genuine h₀ S k hz).self_of_nhds).1.self_of_nhds.2
  have hl := (narrowed_germ hr hx (genuine h₀ S l hu).self_of_nhds).1.self_of_nhds.2
  let _ : Smooth ((Q).curve i x).prestable.projection :=
    inferInstanceAs (Smooth (Y).prestable.projection)
  have hp := (F).total_injective i hx hk hl he
  have h₁ := (S.patch k).family_at R₄ h₀ D₄ (atlas h₄) (atlas h₅)
    (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz))
  have h₂ := (S.patch l).family_at R₄ h₀ D₄ (atlas h₄) (atlas h₅)
    (ball_subset_closedBall (ball_subset_ball (S.disk l).small_lt.le hu))
  have hv : (S.disk k).point z = (S.disk l).point u := by
    let _ : IsClosedImmersion (o₁ x) := isClosedImmersion_of_comp_eq_id
      ((Q).family i).ground _ ((Q i).coordinates.ground_eq hx)
    exact (cancel_mono (j₁)).mp (h₁.symm.trans (hp.trans h₂))
  exact ⟨⟨hz,u,hu,hv⟩,(S.disk k).small.transfer_eq (S.disk l).small hz hu hv,hv⟩

theorem spin_old_deriv_change (hz : z ∈ (δ).source)
    (ha : AnalyticAt ℂ (X l) ((δ) z)) :
    deriv (X k) z = deriv (X l) ((δ) z) * deriv (δ) z := by
  have hh : (X k) =ᶠ[𝓝 z] (X l) ∘ (δ) := by
    filter_upwards [(δ).open_source.eventually_mem hz] with y hy
    have he := (S.family_position R₄ h₀ D₄ (atlas h₄) (atlas h₅) k l hy).self_of_nhds
    rw [Function.comp_apply,(T₄).fibre y hy] at he
    change (c ((F).total i x ((H k) (x,y)))).2 = (c ((F).total i x ((H l) (x,(δ) y)))).2
    rw [he]
  rw [hh.deriv_eq,deriv_comp _ ha.differentiableAt ((T₄).hol z hz)]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
