import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalAtlas

/-! The old marked sections have zero relative velocity after contraction. -/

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

local notation "A₁" => StableMarkedFamilyOver.family (Pieces.family (Q) i)
local notation "A₂" => StableMarkedFamilyOver.family (Pieces.family (P₄) j₄)
local notation "M₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable A₁)
local notation "M₂" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable A₂)
local notation "p₁" => LocalChart.point (FramedChart.coordinates (Q i))
local notation "p₂" => LocalChart.point (FramedChart.coordinates (P₄ j₄))
local notation "m" => Projection.onChart (F) i

include hx in
theorem total_succ (t : Fin n) :
    (F).total i x (p₁ x ≫ M₁ t.succ) = p₂ y ≫ M₂ t := by
  let B := (F).fixed i hx (𝟙 _)
  have h := (F).total_fibre i hx (B.source.prestable.marks t.succ)
    (B.source.prestable.section_eq _)
  refine (congrArg ((F).total i x) (cartesianMarks_fst _ B.x _
    B.A.family.prestable.section_eq t.succ).symm).trans (h.trans ?_)
  rw [← Category.assoc,((F).fixed i hx (𝟙 _)).marks]
  exact cartesianMarks_fst _ _ _ (A₂).prestable.section_eq t

include hx in
theorem total_zero :
    (F).total i x (p₁ x ≫ M₁ 0) = (F i).point x ≫ (F).position i := by
  let B := (F).fixed i hx (𝟙 _)
  have h := (F).total_fibre i hx (B.source.prestable.marks 0)
    (B.source.prestable.section_eq _)
  refine (congrArg ((F).total i x) (cartesianMarks_fst _ B.x _
    B.A.family.prestable.section_eq 0).symm).trans (h.trans ?_)
  rw [← Category.assoc]
  have he := (F).fixed_position i hx (𝟙 _)
  change B.point ≫ 𝟙 _ ≫ _ = _ at he
  rw [Category.id_comp] at he
  exact he

variable [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]

include hx in
theorem old_section_chart (t : Fin n) :
    ∃ (J : W × ℂ → Point T) (c : Point T → W × ℂ) (u : W → ℂ),
      H₂ J c (y, 0) ∧ AnalyticAt ℂ u y ∧ u y = 0 ∧
        ∀ᶠ a in 𝓝 y, J (a, u a) = p₂ a ≫ M₂ t := by
  let _ := old_curve_smooth hr hx
  obtain ⟨S⟩ := disk_system hr (Y)
  obtain ⟨l,w,hw,he⟩ := Surface.Variation.cover S (Surface.marked hr (C := Y) t)
  have h₃ := ball_subset_ball (S.disk l).small_lt.le hw
  have h₄ : (S.disk l).point w = (Y).prestable.marks t :=
    (param_point hr _ h₃).symm.trans (congrArg Surface.point he)
  have h₅ := (S.patch l).isolated w (ball_subset_closedBall h₃) t h₄
  subst w
  have hy := (F).mapsChart i hx
  obtain ⟨u,hu,h₆,h₇,_⟩ := leaf_section hy S l t h₄
  exact ⟨_,_,u,(genuine hy S l hw).self_of_nhds,hu,h₆,h₇⟩

variable {v : Model (WP.dimension g (n + 1))}
    (hv : fderiv ℂ ((forget hr).onChart i) x v = 0)
    {σ : Model (WP.dimension g (n + 1)) → ℂ}

include hv in
theorem fibreMotion_succ (h : H₁ H s (x, z))
    (ha : AnalyticAt ℂ σ x) (hz : σ x = z)
    (t : Fin n) (he : ∀ᶠ a in 𝓝 x, H (a, σ a) = p₁ a ≫ M₁ t.succ) :
    fibreMotion hr hx H v z = fderiv ℂ σ x v := by
  subst z
  let _ : Smooth ((Q).curve i x).prestable.projection := inferInstanceAs
    (Smooth ((domains h₁).curve i x).prestable.projection)
  obtain ⟨J,c,u,hJ,hu,hu₀,hu₁⟩ := old_section_chart hr hx t
  have h₀ := narrowed_germ hr hx h
  have hm := (F).analytic i x hx
  let A := fun a => (a, σ a)
  let B := fun a => (a, u a)
  have hA : AnalyticAt ℂ A x := analyticAt_id.prod ha
  have hB : AnalyticAt ℂ B y := analyticAt_id.prod hu
  have hm₁ : ∀ᶠ a in 𝓝 x, (F).image i H (A a) = J (B (m a)) := by
    filter_upwards [he,(Q i).coordinates.isOpen.eventually_mem hx,
      hm.continuousAt.eventually hu₁] with a he₁ ha₁ hu₂
    change (F).total i a (H (a, σ a)) = J (m a, u (m a))
    rw [he₁,hu₂,total_succ hr ha₁ t]
  have e₀ : (F).image i H (x, σ x) = J (y, 0) := by
    refine hm₁.self_of_nhds.trans (congrArg J ?_)
    exact Prod.ext rfl hu₀
  have hf : AnalyticAt ℂ (c ∘ (F).image i H) (A x) := ((F).image_germ i h₀ hJ e₀).1
  have ht := hB.continuousAt.tendsto
  rw [show B y = (y, 0) from Prod.ext rfl hu₀] at ht
  have h₂ : (c ∘ (F).image i H) ∘ A =ᶠ[𝓝 x] B ∘ (m) := by
    filter_upwards [hm₁,hm.continuousAt.eventually (ht.eventually hJ.2.1)] with a ha₁ ha₂
    rw [Function.comp_apply,Function.comp_apply,ha₁]
    exact ha₂
  have hd := DFunLike.congr_fun (h₂.fderiv_eq (𝕜 := ℂ)) v
  rw [fderiv_comp _ hf.differentiableAt hA.differentiableAt,
    fderiv_comp x hB.differentiableAt hm.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hv,map_zero] at hd
  have hd₁ : fderiv ℂ A x v = (v, fderiv ℂ σ x v) := by
    rw [show fderiv ℂ A x = _ from ((hasFDerivAt_id _).prodMk
      ha.differentiableAt.hasFDerivAt).fderiv]
    rfl
  rw [hd₁] at hd
  rw [fibreMotion_eq hr hx hv h hJ e₀]
  exact ((F).image_kernel i h₀ hJ e₀ (v, fderiv ℂ σ x v) hv).mp hd |>.symm

include hv in
theorem fibreMotion_zero (h : H₁ H s (x, z))
    (ha : AnalyticAt ℂ σ x) (hz : σ x = z)
    (he : ∀ᶠ a in 𝓝 x, H (a, σ a) = p₁ a ≫ M₁ 0)
    {J : W × ℂ → Point T} {c : Point T → W × ℂ} {b : W × ℂ}
    (h' : H₂ J c b) (e₀ : (F).image i H (x, z) = J b) :
    let f := c ∘ (F).image i H
    let p := fun a => c ((F i).point a ≫ (F).position i)
    AnalyticAt ℂ p x ∧ (fderiv ℂ f (x, z) (0, 1)).2 ≠ 0 ∧
      (fderiv ℂ p x v).2 =
        (fderiv ℂ σ x v - fibreMotion hr hx H v z) * (fderiv ℂ f (x, z) (0, 1)).2 := by
  subst z
  let _ : Smooth ((Q).curve i x).prestable.projection := inferInstanceAs
    (Smooth ((domains h₁).curve i x).prestable.projection)
  let h₀ := narrowed_germ hr hx h
  let f := c ∘ (F).image i H
  let p := fun a => c ((F i).point a ≫ (F).position i)
  let A := fun a => (a, σ a)
  have hA : AnalyticAt ℂ A x := analyticAt_id.prod ha
  have hf : AnalyticAt ℂ f (A x) := ((F).image_germ i h₀ h' e₀).1
  have he₁ : f ∘ A =ᶠ[𝓝 x] p := by
    filter_upwards [he,(Q i).coordinates.isOpen.eventually_mem hx] with a he₁ ha₁
    change c ((F).total i a (H (a, σ a))) = c ((F i).point a ≫ (F).position i)
    rw [he₁,total_zero hr ha₁]
  refine ⟨(hf.comp hA).congr he₁,(F).image_nonzero i h₀ h' e₀,?_⟩
  let D := fderiv ℂ f (A x)
  let u := fibreMotion hr hx H v (σ x)
  let w := fderiv ℂ σ x v
  have hD : D (v, u) = 0 := by
    change D (v, fibreMotion hr hx H v (σ x)) = 0
    rw [fibreMotion_eq hr hx hv h h' e₀]
    exact ((F).image_lift i h₀ h' e₀ hv).2
  have hd := DFunLike.congr_fun (he₁.fderiv_eq (𝕜 := ℂ)) v
  rw [fderiv_comp _ hf.differentiableAt hA.differentiableAt,ContinuousLinearMap.comp_apply,
    show fderiv ℂ A x = _ from ((hasFDerivAt_id _).prodMk
      ha.differentiableAt.hasFDerivAt).fderiv] at hd
  have hD₁ : D (v, w) = (w - u) • D (0, 1) := by
    rw [← map_smul,show (w - u) • ((0 : V), (1 : ℂ)) = (v, w) - (v, u) from by
      simp [Prod.mk_sub_mk],map_sub,hD,sub_zero]
  exact congrArg Prod.snd ((show fderiv ℂ p x v = D (v, w) from hd.symm).trans hD₁)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
