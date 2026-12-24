import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFrameSection

/-! Analytic dependence of the ordinary universal scale in an affine family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x


open WP.Geometry.SectionConormal SmoothingDensity

variable {S : Scheme.{0}} (p : S ⟶ G₀) (F : StableMarkedCurveFamily S 0 (qₙ + 4))
local notation "w" => Scheme.Opens.ι (good F)
local notation "B₀" => cartesianStableFamily F w

theorem algebraic_scale [IsAffine S] {d : ℕ} (b : Model d → Point S) (x : Model d)
    (hb : AnalyticPoints b x) (hg : ∀ᶠ y in 𝓝 x, b y ≫ p = 𝟙 _)
    (hs : Smooth (cartesianStableFamily F (b x)).prestable.projection)
    (R : unit S ≅ markedCotangent F 0) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      ∃ _ : Smooth (cartesianStableFamily F (b y)).prestable.projection,
        normalizedScale (cartesianStableFamily F (b y)) (fibreFrame (b y) R) = f y := by
  have hm : Set.range (b x) ⊆ Set.range w := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact Submersion.good_of_smooth F (b x) hs
  let u := IsOpenImmersion.lift w (b x) hm
  have hu : b x ≫ 𝟙 _ = u ≫ w ≫ 𝟙 _ := by
    rw [Category.comp_id, Category.comp_id, IsOpenImmersion.lift_fac]
  obtain ⟨V, hV, l, r, v, hl, hv, hv'⟩ := Position.immersed_lift (𝟙 _) (𝟙 _) w hb
    (Eventually.of_forall fun y => ⟨b y, rfl⟩) u hu
  rw [Category.comp_id, Category.comp_id] at hl
  have he : ∀ᶠ y in 𝓝 x, (v y ≫ r) ≫ w = b y := by
    filter_upwards [hv'] with y hy
    rw [Category.assoc, ← hl, hy]
  obtain ⟨a, ha, ha'⟩ := good_frame h₅ p F
  obtain ⟨z, hz⟩ := normalized_section F (b x) w R p a ha ha'
  let d₀ := normalizedScale (cartesianStableFamily F (b x)) (fibreFrame (b x) R)
  unfold AnalyticPoints RegularNear at hv
  refine ⟨fun y => complexPointEval (v y) (r.appTop z) * d₀,
    (hv.self_of_nhds (r.appTop z)).mul analyticAt_const, ?_⟩
  filter_upwards [he, hg] with y hy hy'
  let e := (Tail.stage F w _ _ hy).inv
  have hh : Smooth (cartesianStableFamily F (b y)).prestable.projection := by
    let _ := good_smooth F
    rw [← e.hom_over]
    change Smooth (e.iso.hom ≫ pullback.snd (B₀).prestable.projection _)
    infer_instance
  refine ⟨hh, ?_⟩
  rw [complexPointEval_comap]
  exact hz _ hy' _ hy

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
