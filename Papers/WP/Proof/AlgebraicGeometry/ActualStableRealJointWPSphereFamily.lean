import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMark

/-! Analytic motion of every finite normalized label on any smooth parameter germ. -/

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

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere

open SmoothingDensity

variable {S : Scheme.{0}} (p : S ⟶ G₀) (F : StableMarkedCurveFamily S 0 n)
local notation "w" => Scheme.Opens.ι (good F)
local notation "B₀" => cartesianStableFamily F w

theorem good_frame :
    ∃ a : (B₀).prestable.curve ⟶ projectiveLine ℂ,
      IsPullback a (B₀).prestable.projection (lineStructureMorphism ℂ) (w ≫ p) ∧
      ∀ j, (B₀).prestable.marks (three hr j) ≫ a = (w ≫ p) ≫ specialPoint ℂ j := by
  let _ := good_smooth F
  let _ : Smooth (𝟙 _ ≫ (B₀).prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension (B₀) (𝟙 _)
  rw [Category.id_comp] at hd
  exact relative_frame hr (w ≫ p) (B₀) (actualMarkedIrreducibleFibres_of_smooth (w ≫ p) (B₀))

theorem affine_family [IsAffine S] {d : ℕ} (b : Model d → Point S) (x : Model d)
    (hb : AnalyticPoints b x) (hg : ∀ᶠ y in 𝓝 x, b y ≫ p = 𝟙 _)
    (hs : Smooth (cartesianStableFamily F (b x)).prestable.projection)
    (j : Fin n) (hj : j ≠ three hr 2) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      ∃ _ : Smooth (cartesianStableFamily F (b y)).prestable.projection,
        marked hr j = loc hr (cartesianStableFamily F (b y)) false (f y) := by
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
  obtain ⟨a, ha, ha'⟩ := good_frame hr p F
  let m := r ≫ (B₀).prestable.marks j ≫ a
  obtain ⟨z, hz⟩ := finite_mark hr (cartesianStableFamily F (b x)) j hj
  rw [relative_point hr p F w a ha ha' _ hg.self_of_nhds _ he.self_of_nhds j] at hz
  rw [Category.assoc] at hz
  have hm' : ∀ᶠ y in 𝓝 x, (v y ≫ m) ≫ lineStructureMorphism ℂ = 𝟙 _ := by
    filter_upwards [he, hg] with y hy hy'
    rw [show m = _ from rfl, Category.assoc, Category.assoc, Category.assoc, ha.w,
      ← Category.assoc ((B₀).prestable.marks j), (B₀).prestable.section_eq, Category.id_comp,
      ← Category.assoc, ← Category.assoc, hy, hy']
  obtain ⟨f, hf, h⟩ := affine_mark m hv z hz hm'
  refine ⟨f, hf, ?_⟩
  filter_upwards [he, hg, h] with y hy hy' hfy
  let e := (Tail.stage F w _ _ hy).inv
  have hh : Smooth (cartesianStableFamily F (b y)).prestable.projection := by
    let _ := good_smooth F
    rw [← e.hom_over]
    change Smooth (e.iso.hom ≫ pullback.snd (B₀).prestable.projection _)
    infer_instance
  refine ⟨hh, (mark_value hr _ j _).mp ?_⟩
  rw [relative_point hr p F w a ha ha' _ hy' _ hy j, Category.assoc]
  exact hfy

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
