import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuadraticHol
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCover

/-! Genuine old-family coordinates at every point of a smooth source fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
open WP.Geometry.Prestable Surface Surface.Variation Surface.Realizable Forget.Fibre
open Metric
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P₄" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "W" => Model (WP.dimension g n)
variable {i : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
local notation "j₄" => Projection.onIndex (F) i
local notation "y" => Projection.onChart (F) i x
local notation "T" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Pieces.family (P₄) j₄)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Pieces.family (P₄) j₄)))
local notation "Y" => Pieces.curve (P₄) j₄ y
local notation "H₀" => System.FamilyGerm (P := Q) (j := i)
local notation "H₁" => System.FamilyGerm (P := domains h₁) (j := i)
local notation "H₂" => System.FamilyGerm (P := P₄) (j := j₄)

variable {H : Model (WP.dimension g (n + 1)) × ℂ →
    Point ((domains (stable_succ hr)).family i).family.prestable.curve}
    {s : Point ((domains (stable_succ hr)).family i).family.prestable.curve →
      Model (WP.dimension g (n + 1)) × ℂ} {z : ℂ}

include hx in
theorem narrowed_germ (h : H₁ H s (x, z)) : H₀ H s (x, z) := by
  refine ⟨?_,h.2⟩
  filter_upwards [h.1,continuousAt_fst.eventually
    ((Q i).coordinates.isOpen.eventually_mem hx)] with t ht ht'
  exact ⟨ht',ht.2⟩

variable [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]

include hx in
theorem old_curve_smooth : Smooth (Y).prestable.projection := by
  let B := (F).fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    inferInstanceAs (Smooth ((domains h₁).curve i x).prestable.projection)
  let _ := smooth_contract_iso hr B
  rw [← IsIso.inv_hom_id_assoc B.contract (Y).prestable.projection,B.over_base]
  infer_instance

include hx in
theorem old_image_chart (H : V × ℂ → Point ((domains h₁).family i).family.prestable.curve)
    (z : ℂ) :
    ∃ (J : W × ℂ → Point T) (c : Point T → W × ℂ) (w : ℂ),
      (∀ᶠ q in 𝓝 (y, w), H₂ J c q) ∧ (F).image i H (x, z) = J (y, w) := by
  let _ := old_curve_smooth hr hx
  let p := (F).image i H (x, z)
  let t := (P₄ j₄).coordinates.point y
  let u := pullback.lift p (𝟙 (Spec (CommRingCat.of ℂ))) (show p ≫ pr = 𝟙 _ ≫ t from
    ((F).total_base i hx _).trans (Category.id_comp _).symm)
  let q : Surface hr (Y) := ⟨u,pullback.lift_snd _ _ _⟩
  obtain ⟨S⟩ := disk_system hr (Y)
  obtain ⟨l,w,hw,he⟩ := Surface.Variation.cover S q
  have hy := (F).mapsChart i hx
  refine ⟨_,_,w,genuine hy S l hw,?_⟩
  rw [through hy S l hw,he]
  exact (pullback.lift_fst _ _ _).symm

def fibreMotion (H : V × ℂ → Point ((domains h₁).family i).family.prestable.curve)
    (v : V) (z : ℂ) : ℂ :=
  let c := (old_image_chart hr hx H z).choose_spec.choose
  Projection.fixedPart (c ∘ (F).image i H) v (x, z)

variable {v : Model (WP.dimension g (n + 1))}
    (hv : fderiv ℂ ((forget hr).onChart i) x v = 0)

include hv in
theorem fibreMotion_eq (h : H₁ H s (x, z)) {J : W × ℂ → Point T} {c : Point T → W × ℂ}
    {b : W × ℂ} (h' : H₂ J c b) (e : (F).image i H (x, z) = J b) :
    fibreMotion hr hx H v z = Projection.fixedPart (c ∘ (F).image i H) v (x, z) := by
  let _ : Smooth ((Q).curve i x).prestable.projection := inferInstanceAs
    (Smooth ((domains h₁).curve i x).prestable.projection)
  let h₀ := narrowed_germ hr hx h
  obtain ⟨w,hw,he⟩ := (old_image_chart hr hx H z).choose_spec.choose_spec
  have hh := (F).image_lift_change i h₀ hw.self_of_nhds he hv h₀ h' e rfl
  rw [h.2.1.fderiv_eq (𝕜 := ℂ),fderiv_id] at hh
  exact congrArg Prod.snd hh

include hv in
theorem fibreMotion_local (h : ∀ᶠ q in 𝓝 (x, z), H₁ H s q) :
    ∃ f : V × ℂ → ℂ, AnalyticAt ℂ f (x, z) ∧
      ∀ᶠ t in 𝓝 z, fibreMotion hr hx H v t = f (x, t) := by
  let _ : Smooth ((Q).curve i x).prestable.projection := inferInstanceAs
    (Smooth ((domains h₁).curve i x).prestable.projection)
  obtain ⟨J,c,w,hw,he⟩ := old_image_chart hr hx H z
  have h₀ := narrowed_germ hr hx h.self_of_nhds
  obtain ⟨ha,hb,hc⟩ := (F).image_germ i h₀ hw.self_of_nhds he
  refine ⟨_,((F).image_lift i h₀ hw.self_of_nhds he hv).1,?_⟩
  have ht := ha.continuousAt.tendsto
  rw [hb] at ht
  have ht₁ : Tendsto (fun t => (x, t)) (𝓝 z) (𝓝 (x, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht₁.eventually h,ht₁.eventually (ht.eventually hw),ht₁.eventually hc]
    with t ht₀ ht₂ ht₃
  exact fibreMotion_eq hr hx hv ht₀ ht₂ ht₃.1.symm

include hv in
theorem fibreMotion_change {H' : V × ℂ → Point ((domains h₁).family i).family.prestable.curve}
    {s' : Point ((domains h₁).family i).family.prestable.curve → V × ℂ} {z' : ℂ}
    (h : H₁ H s (x, z)) (g : H₁ H' s' (x, z')) (he : H (x, z) = H' (x, z')) :
    fderiv ℝ (s' ∘ H) (x, z) (v, fibreMotion hr hx H v z) =
      (v, fibreMotion hr hx H' v z') := by
  let _ : Smooth ((Q).curve i x).prestable.projection := inferInstanceAs
    (Smooth ((domains h₁).curve i x).prestable.projection)
  obtain ⟨w,hw,he₀⟩ := (old_image_chart hr hx H z).choose_spec.choose_spec
  obtain ⟨w',hw',he₁⟩ := (old_image_chart hr hx H' z').choose_spec.choose_spec
  rw [(h.transition g he).1.differentiableAt.fderiv_restrictScalars ℝ]
  exact (F).image_lift_change i (narrowed_germ hr hx h) hw.self_of_nhds he₀ hv
    (narrowed_germ hr hx g) hw'.self_of_nhds he₁ he

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
