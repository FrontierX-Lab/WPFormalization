import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusHessian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePositive

/-! The two total charts on a moving overlap observe isomorphic pointed fibres. -/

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
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k

section
variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


theorem fibre_on_overlap (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∀ t, (S.disk l).point ((T₄).coord z) ≠ (Y).prestable.marks t := by
  have he : (S.disk k).point z = (S.disk l).point ((T₄).coord z) :=
    ((S.disk k).small.moves (S.disk l).small hz).2
  rw [← he]
  exact ho

theorem fibre_sheet (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    AnalyticAt ℂ (L) (x, z) ∧ (L) (x, z) ∈ valid h₅ (D).i ∧
      ∀ᶠ p in 𝓝 (x, z), Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hp := (D).observes_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  exact ⟨((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).1,
    observed_valid hp.self_of_nhds he.self_of_nhds, hp⟩

theorem fibre_overlap (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∃ a : Arrow (comparisons h₅), a.i = (D).i ∧ a.j = (S.patch l).i ∧
      (L) (x, z) ∈ a.branch.change.source ∧
      a.branch.change ∘ (L) =ᶠ[𝓝 (x, z)] (L₁) ∘ (F₄) := by
  obtain ⟨hf, hv, hp⟩ := fibre_sheet hx S k hz.1 ho
  have hg := fibre_sheet hx S l ((T₄).coord.map_source hz).1
    (fibre_on_overlap hx S k l hz ho)
  rw [← (T₄).fibre z hz] at hg
  have ht : AnalyticAt ℂ (F₄) (x, z) :=
    ((S.patch k).cross_overlap (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
      (System.Motion.expand k l hz).1).1
  have hq := S.family_position R₄ hx D₄ (atlas h₄) (atlas h₅) k l hz
  refine arrow_germ_total (comparisons h₅) hf (hg.1.comp ht) ?_ ?_ ?_
  · have h := hv.1
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  · have h := hg.2.1.1
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  filter_upwards [hp, ht.continuousAt.eventually hg.2.2, hq,
    (continuous_fst.tendsto (x, z)).eventually (Patch.smooth_near hx inferInstance)]
    with y hy hy' he hs
  change Patch.observes (j := i) (forget h₄) (S.patch l).i _ _ ((H₁) ((F₄) y)) at hy'
  rw [(T₄).fst, show (H₁) ((F₄) y) = (H) y from he] at hy'
  change Patch.observes (j := i) (forget h₄) (D).i ((L) y) y.1 ((H) y) at hy
  have hi := Patch.identified (j := i) (F := forget h₄) (p := y.1) hs.2 hy hy'
  exact hi

end

/- The relative Hessian of the marked stable weight pulls back on punctured overlaps. -/
section
variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


theorem fibre_overlap_weight (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∃ c : B → ℂ, AnalyticAt ℂ c (x, z) ∧ c (x, z) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (x, z), w₄ p + Real.log (Complex.normSq (c p)) = w₁ ((F₄) p) := by
  obtain ⟨hf, hv, hp⟩ := fibre_sheet hx S k hz.1 ho
  obtain ⟨a, ha, hb, hc, hd⟩ := fibre_overlap hx S k l hz ho
  let χ := (Pieces.line (comparisons h₅) 0).changeFrame a
  have hχ : AnalyticAt ℂ χ ((L) (x, z)) := change_holomorphic (comparisons h₅) 0 a _ hc
  have hn : χ ((L) (x, z)) ≠ 0 := (Pieces.line (comparisons h₅) 0).nonzero a _ hc
  refine ⟨fun p => (χ ((L) p))⁻¹, (hχ.comp hf).inv hn, inv_ne_zero hn, ?_⟩
  filter_upwards [hd, hf.continuousAt.eventually (a.branch.change.open_source.eventually_mem hc),
    hf.continuousAt.eventually ((valid_open h₅ (D).i).eventually_mem hv)] with y hq hm hk
  change a.branch.change ((L) y) = (L₁) ((F₄) y) at hq
  rw [← ha] at hk
  have hs := square_compatible h₄ U₄ a _ hm hk
  have hi := (Complex.normSq_pos.mpr ((Pieces.line (comparisons h₅) 0).nonzero a _ hm)).ne'
  have hn : hyperbolicSquare h₄ U₄ a.j (a.branch.change ((L) y)) ≠ 0 := by
    have h' : 0 < hyperbolicSquare h₄ U₄ a.i ((L) y) := (N₄).positive a.i _ hk
    intro hh
    rw [hs, hh, mul_zero] at h'
    exact lt_irrefl 0 h'
  change Real.log (hyperbolicSquare h₄ U₄ (D).i ((L) y)) + _ =
    Real.log (hyperbolicSquare h₄ U₄ (S.patch l).i ((L₁) ((F₄) y)))
  rw [← ha, ← hb, ← hq, hs]
  change Real.log (Complex.normSq (χ ((L) y)) *
    hyperbolicSquare h₄ U₄ a.j (a.branch.change ((L) y))) + _ = _
  have hχ' : Complex.normSq (χ ((L) y)) ≠ 0 := hi
  rw [Real.log_mul hχ' hn, map_inv₀, Real.log_inv]
  ring

theorem fibre_total_pull (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : B) :
    hessian K w₄ u v (x, z) =
      hessian K w₁ (fderiv ℝ (F₄) (x, z) u) (fderiv ℝ (F₄) (x, z) v) ((F₄) (x, z)) := by
  obtain ⟨hf, hv, _⟩ := fibre_sheet hx S k hz.1 ho
  have hg := fibre_sheet hx S l ((T₄).coord.map_source hz).1
    (fibre_on_overlap hx S k l hz ho)
  rw [← (T₄).fibre z hz] at hg
  obtain ⟨a, ha, he⟩ := extend_germ (leaf_weight_smooth N₄ hx S k hf hv)
  obtain ⟨b, hb, hh⟩ := extend_germ (leaf_weight_smooth N₄ hx S l hg.1 hg.2.1)
  obtain ⟨c, hc, hn, h⟩ := fibre_overlap_weight hx S k l hz ho
  have hd := (T₄).smooth z hz
  have hG : Physical.Liouville.Gauge K a b (F₄) (x, z) := by
    apply gauge_of_unit hc hn
    filter_upwards [he, hd.self_of_nhds.continuousAt.eventually hh, h] with p hp hp' hq
    rw [hp, show b ((F₄) p) = _ from hp', hq]
  rw [← total_germ he, ← total_germ hh]
  exact gauge_pull hG ha hb hd ((T₄).linear z hz) u v

end

/- Divide the marked stable horizontal curvature square by the positive vertical area. -/
section
theorem fibre_positive_ratio (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    0 < hessian K w₄ A₄ B₄ (x, z) ∧
      hessian K w₄ A₄ B₄ (x, z) * residual J₄ φ₄ u v (x, z) =
        -(π / 2) * twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz)
  obtain ⟨f, hf, hg⟩ := extend_germ (hs.mono fun _ h => h.1)
  have hc : asComplex f =ᶠ[𝓝 (x, z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
  have hq : Equation Z₄ (asComplex f) (x, z) := by
    refine ⟨Eventually.of_forall fun _ => asComplex_smooth hf.contDiffAt,
      Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [hs.self_of_nhds.2.2.2, mixed_germ hc Z₄ Z₄, hc] with p hp ht hp'
    rw [ht, hp, Liouville.area, Liouville.area, hp']
  have hw (a b : B) : hessian K w₄ a b (x, z) = -hessian K f a b (x, z) := by
    rw [fibre_hessian hx S k hz ho, total_germ hg]
  have hr : residual J₄ f u v (x, z) = residual J₄ φ₄ u v (x, z) :=
    congrArg Complex.im (geo_germ hc Z₄ (basePair J₄ u) (basePair J₄ v)).self_of_nhds
  have ha : K A₄ = B₄ := Prod.ext (map_zero (J₄)) (mul_one _)
  have hb : K B₄ = -A₄ := Prod.ext ((map_zero (J₄)).trans neg_zero.symm) Complex.I_mul_I
  have hh := hessian_rotate K hf A₄ A₄ (x := (x, z)) (by rw [ha, hb])
  have h₀ : pair K A₄ = Z₄ := Prod.ext rfl ha
  rw [ha, h₀, hq.2.2.self_of_nhds, area_ofReal, Complex.ofReal_re] at hh
  have hv : hessian K w₄ A₄ B₄ (x, z) = Real.exp (f (x, z)) / π := by
    rw [hw, hh, neg_div, neg_neg]
  have ht : 2 * π ^ 2 * twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
      -4 * Real.exp (f (x, z)) * residual J₄ f u v (x, z) := by
    simp only [twoTwo, hw, neg_mul_neg]
    exact coefficient_square J₄ hf u v _ hq
  rw [hv, ← hr]
  refine ⟨by positivity, ?_⟩
  field_simp
  linear_combination ht / 2

end

/- The vertical and top coefficients have the same Jacobian on punctured overlaps. -/
section
variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


open Relative

theorem fibre_overlap_density (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    let R := |(fderiv ℝ (T₄).coord z).det|
    let p := (x, (T₄).coord z)
    hessian K w₄ A₄ B₄ (x, z) = R * hessian K w₁ A₄ B₄ p ∧
      twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
        R * twoTwo (hessian K w₁) (hessian K w₁) (hor u) (hor v) A₄ B₄ p := by
  let T := T₄
  let d := fderiv ℝ T.F (x, z)
  obtain ⟨hg, h', _⟩ := fibre_sheet hx S l ((T₄).coord.map_source hz).1
    (fibre_on_overlap hx S k l hz ho)
  obtain ⟨b, hb, he⟩ := extend_germ (leaf_weight_smooth N₄ hx S l hg h')
  let W := extDeriv (dc K b)
  have hw (a c : B) : hessian K w₁ a c (x, T.coord z) = coefficients W a c (x, T.coord z) := by
    rw [← total_germ he, show coefficients W = _ from read_hessian K hb]
  have hp (a c : B) :
      hessian K w₄ a c (x, z) = coefficients W (d a) (d c) (x, T.coord z) := by
    rw [fibre_total_pull hx S k l hz ho, T.fibre z hz, hw]
  dsimp only
  constructor
  · rw [hp, hw, (T.hol z hz).fderiv_restrictScalars ℝ]
    unfold d
    rw [T.normal hz, T.normal hz]
    let V' := (W (x, T.coord z)).toAlternatingMap.compLinearMap
      (ContinuousLinearMap.inr ℝ (Model d₄) ℂ).toLinearMap
    have hv (r s : ℂ) : V' ![r, s] = W (x, T.coord z) ![ver (Model d₄) r, ver (Model d₄) s] := by
      change W _ (⇑(ContinuousLinearMap.inr ℝ (Model d₄) ℂ) ∘ ![r, s]) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    have hq := Density.area V' (fderiv ℂ T.coord z)
    rw [hv, hv] at hq
    exact hq
  have hd : twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (coefficients W) (coefficients W)
        (d (hor u)) (d (hor v)) (d A₄) (d B₄) (x, T.coord z) := by
    simp only [twoTwo, hp]
  have hq : twoTwo (hessian K w₁) (hessian K w₁) (hor u) (hor v) A₄ B₄ (x, T.coord z) =
      twoTwo (coefficients W) (coefficients W) (hor u) (hor v) A₄ B₄ (x, T.coord z) := by
    simp only [twoTwo, hw]
  rw [hd, hq, read_wedge, read_wedge, (T.hol z hz).fderiv_restrictScalars ℝ]
  unfold d
  rw [T.normal hz, T.normal hz]
  have hv := volume_change (actualRealContinuousWedge 2 2 (W (x, T.coord z))
    (W (x, T.coord z))).toAlternatingMap (d (hor u)) (d (hor v)) (fderiv ℂ T.coord z)
  unfold d at hv
  rw [T.tangent hz, T.tangent hz] at hv
  exact hv

end

/- The residual is a scalar on the punctured fibre and the diagonal trace is a norm. -/
section
variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


theorem fibre_residual (hz : z ∈ ((S.disk k).small.change (S.disk l).small).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    residual J₄ φ₄ u v (x, z) =
      residual J₄ φ₁ u v (x, ((S.disk k).small.change (S.disk l).small) z) := by
  obtain ⟨ha, hb⟩ := fibre_overlap_density hx S k l hz ho u v
  obtain ⟨hp, ht⟩ := fibre_positive_ratio hx S k hz.1 ho u v
  have hq := (fibre_positive_ratio hx S l ((T₄).coord.map_source hz).1
    (fibre_on_overlap hx S k l hz ho) u v).2
  change _ = residual J₄ φ₁ u v (x, (T₄).coord z)
  apply mul_left_cancel₀ hp.ne'
  rw [ht, hb, ha, mul_assoc _ _ (residual _ _ _ _ _), hq]
  ring

open scoped ComplexConjugate

theorem fibre_diagonal (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u : Model d₄) :
    traceWedge (deformation J₄ φ₄ u (x, z)) (deformation J₄ φ₄ (J₄ u) (x, z)) =
      4 * Real.exp (φ₄ (x, z)) * Complex.normSq (tangent J₄ φ₄ u (x, z)) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz)
  obtain ⟨f, hf, hg⟩ := extend_germ (hs.mono fun _ h => h.1)
  have hc : asComplex f =ᶠ[𝓝 (x, z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
  have hm (a) : tangent J₄ φ₄ a (x, z) = tangent J₄ f a (x, z) :=
    (mu_germ hc Z₄ (basePair J₄ a)).self_of_nhds.symm
  rw [deformation, deformation, beltrami, beltrami, trace_beta]
  change _ * (tangent J₄ φ₄ u (x, z) * conj (tangent J₄ φ₄ (J₄ u) (x, z))).im = _
  rw [hm, hm, tangent_rotate Relative.complex_square hf, map_mul, Complex.conj_I,
    mul_left_comm _ (-Complex.I), Complex.mul_conj]
  simp

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
