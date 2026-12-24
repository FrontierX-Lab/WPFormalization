import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistForm

/-! Every point of the old chart lifts to an actual fibre patch. -/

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

theorem spin_image_at (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    (G k) (x,z) = (F).total i x ((S.disk k).point z ≫ j₁) := by
  change (F).total i x ((H k) (x,z)) = _
  rw [(S.patch k).family_at R₄ h₀ D₄ (atlas h₄) (atlas h₅)
    (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz))]
  rfl

set_option maxHeartbeats 800000 in
-- Identify the two fibre inclusions and invert the contraction on the smooth source.
theorem spin_image_cover (hc : H₀ J c (m₀ x, w)) :
    ∃ (l : Fin S.size) (z : ℂ), z ∈ ball (0 : ℂ) (S.disk l).small.r ∧
      (G l) (x,z) = J (m₀ x, w) := by
  let B := (F).fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    inferInstanceAs (Smooth (Y).prestable.projection)
  let _ := smooth_contract_iso hr B
  let p := J (m₀ x, w)
  let q := pullback.lift p (𝟙 _) (show p ≫ π₀ = 𝟙 _ ≫ o₀ (m₀ x) from
    hc.1.self_of_nhds.2.trans (Category.id_comp _).symm)
  let v := q ≫ inv B.contract
  have he : v ≫ B.contract = q := by rw [show v = _ from rfl,Category.assoc,
      IsIso.inv_hom_id,Category.comp_id]
  have hv : v ≫ (Y).prestable.projection = 𝟙 _ := by
    change v ≫ B.source.prestable.projection = 𝟙 _
    rw [← B.over_base,← Category.assoc,he]
    exact pullback.lift_snd _ _ _
  obtain ⟨l,z,hz,hz'⟩ := S.covers ⟨v,hv⟩
  have hs : z ∈ ball (0 : ℂ) (S.disk l).small.r := by
    exact ball_subset_ball (show (S.disk l).r / 4 ≤ (S.disk l).small.r by
      change (S.disk l).r / 4 ≤ (S.disk l).r * (2/3)
      linarith [(S.disk l).pos]) hz
  refine ⟨l,z,hs,?_⟩
  have hp : (S.disk l).point z = v := hz'
  rw [spin_image_at hr hx S l hs,hp,(F).total_fibre i hx v hv,← Category.assoc,he]
  exact pullback.lift_fst _ _ _

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
