import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormRead

/-! A coordinate coefficient for the cotangent on the entire old chart. -/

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

local notation "X" j:max => spinOldRead hr hx S j c
local notation "q" j:max => fibre_quadratic h₀ S j

set_option maxHeartbeats 850000 in
-- On overlaps both factors pick up the square of the same transition derivative.
theorem spin_old_unique (l : Fin S.size) {u : ℂ}
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hu : u ∈ ball (0 : ℂ) (S.disk l).small.r)
    (hc : H₀ J c (m₀ x, w)) (he : (G k) (x, z) = J (m₀ x, w))
    (hf : (G l) (x, u) = J (m₀ x, w)) (v : Model d₄) :
    (q k) v z / deriv (X k) z ^ 2 = (q l) v u / deriv (X l) u ^ 2 := by
  obtain ⟨hd,h₀',hp⟩ := spin_old_overlap hr hx S k l hz hu (he.trans hf.symm)
  by_cases ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t
  · have hh := spin_quadratic_patch hr hx S k l hd ho v
    obtain ⟨ha,_,hn,_⟩ := spin_old_read hr hx S l hu hc hf
    obtain ⟨_,_,hm,_⟩ := spin_old_read hr hx S k hz hc he
    rw [← h₀'] at ha
    have hg := spin_old_deriv_change hr hx S k l hd ha
    rw [h₀'] at hh hg
    rw [div_eq_div_iff (pow_ne_zero _ hm) (pow_ne_zero _ hn),hg,hh]
    ring
  push Not at ho
  obtain ⟨t,ht⟩ := ho
  have hv := hp.symm.trans ht
  have h₁ := (S.patch k).isolated _ (ball_subset_closedBall
    (ball_subset_ball (S.disk k).small_lt.le hz)) t ht
  have h₂ := (S.patch l).isolated _ (ball_subset_closedBall
    (ball_subset_ball (S.disk l).small_lt.le hu)) t hv
  subst z u
  have h₃ : k = l := S.distinct hp
  subst l
  rfl

def spinOldForm (J : W × ℂ → Point T) (c : Point T → W × ℂ) (v : Model d₄) (w : ℂ) : ℂ :=
  Classical.epsilon fun a => ∃ (l : Fin S.size) (z : ℂ),
    z ∈ ball (0 : ℂ) (S.disk l).small.r ∧ (G l) (x, z) = J (m₀ x, w) ∧
    a = (q l) v z / deriv (spinOldRead hr hx S l c) z ^ 2

theorem spin_old_form (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hc : H₀ J c (m₀ x, w)) (he : (G k) (x, z) = J (m₀ x, w)) (v : Model d₄) :
    spinOldForm hr hx S J c v w = (q k) v z / deriv (X k) z ^ 2 := by
  let P := fun a => ∃ (l : Fin S.size) (u : ℂ),
    u ∈ ball (0 : ℂ) (S.disk l).small.r ∧ (G l) (x, u) = J (m₀ x, w) ∧
    a = (q l) v u / deriv (X l) u ^ 2
  have h : ∃ a, P a := ⟨_,k,z,hz,he,rfl⟩
  obtain ⟨l,u,hu,hf,hq⟩ := Classical.epsilon_spec h
  exact hq.trans (spin_old_unique hr hx S l k hu hz hc hf he v)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
