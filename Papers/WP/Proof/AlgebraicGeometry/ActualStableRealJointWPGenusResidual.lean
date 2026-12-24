import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusHessian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCentredMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGeoMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMassSupport

/-! Horizontal curvature for holomorphic translations which fix the central fibre. -/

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

section
local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


open Relative

variable (σ : Model (WP.dimension g n) → ℂ)

def fibre_shift (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) : Relative.Change J₄ x where
  coord := OpenPartialHomeomorph.refl ℂ
  F p := (p.1, σ p.1 + p.2)
  fst _ := rfl
  fibre z _ := Prod.ext rfl (show σ x + z = z by rw [h₀, zero_add])
  hol _ _ := differentiableAt_id
  smooth z _ := by
    have h : AnalyticAt ℂ (fun p : B => (p.1, σ p.1 + p.2)) (x, z) :=
      analyticAt_fst.prod ((ha.comp analyticAt_fst).add analyticAt_snd)
    exact h.eventually_analyticAt.mono fun _ he => he.contDiffAt.restrict_scalars ℝ
  linear z _ := by
    have h : AnalyticAt ℂ (fun p : B => (p.1, σ p.1 + p.2)) (x, z) :=
      analyticAt_fst.prod ((ha.comp analyticAt_fst).add analyticAt_snd)
    filter_upwards [h.eventually_analyticAt] with p hp v
    rw [hp.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (fun t : B => (t.1, σ t.1 + t.2)) p) Complex.I v

theorem shifted_square (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {a b : B → ℝ}
    (hf : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ b)
    (he : a =ᶠ[𝓝 (x, z)] b ∘ (fibre_shift σ ha h₀).F) (u v : Model d₄) :
    twoTwo (hessian K a) (hessian K a) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (hessian K b) (hessian K b) (hor u) (hor v) A₄ B₄ (x, z) := by
  let T := fibre_shift σ ha h₀
  have hz : z ∈ T.coord.source := Set.mem_univ _
  have h (r s : B) : coefficients (extDeriv (dc K a)) r s (x, z) =
      coefficients (extDeriv (dc K b)) (fderiv ℝ T.F (x, z) r)
        (fderiv ℝ T.F (x, z) s) (T.F (x, z)) := by
    rw [read_hessian K hf, read_hessian K hg]
    exact Relative.pull he hf hg (T.smooth z hz) (T.linear z hz) r s
  have hh := T.wedge_change hz hf hg he h u v
  have hdet : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
  rw [show ⇑T.coord = id from rfl, fderiv_id, hdet, abs_one, one_mul,
    Relative.wedge, Relative.wedge, read_hessian K hf, read_hessian K hg] at hh
  exact hh

end

/- Holomorphic centering fixes the residual of a punctured Liouville metric. -/
section
local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


theorem residual_shift {σ : Model d₄ → ℂ}
    (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {f g : B → ℝ}
    (hf : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ f p)
    (hg : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ g p)
    (hq : Equation Z₄ (asComplex f) (x, z)) (hr : Equation Z₄ (asComplex g) (x, z))
    (he : f =ᶠ[𝓝 (x, z)] g ∘ (fibre_shift σ ha h₀).F) (u v : Model d₄) :
    residual J₄ f u v (x, z) = residual J₄ g u v (x, z) := by
  obtain ⟨a, ha', ea⟩ := extend_germ hf
  obtain ⟨b, hb', eb⟩ := extend_germ hg
  let T := fibre_shift σ ha h₀
  have hz : z ∈ T.coord.source := Set.mem_univ _
  have ht : Tendsto T.F (𝓝 (x, z)) (𝓝 (x, z)) := by
    have h := (T.smooth z hz).self_of_nhds.continuousAt.tendsto
    rw [T.fibre z hz] at h
    exact h
  have hh : a =ᶠ[𝓝 (x, z)] b ∘ T.F := ea.trans (he.trans (eb.symm.comp_tendsto ht))
  have l {m n : B → ℝ} (hm : ContDiff ℝ ∞ m) (em : m =ᶠ[𝓝 (x, z)] n)
      (hn : Equation Z₄ (asComplex n) (x, z)) :
      2 * π ^ 2 * twoTwo (hessian K m) (hessian K m) (hor u) (hor v) A₄ B₄ (x, z) =
        -4 * Real.exp (m (x, z)) * residual J₄ n u v (x, z) := by
    have h : asComplex m =ᶠ[𝓝 (x, z)] asComplex n := em.fun_comp Complex.ofReal
    have hs : Equation Z₄ (asComplex m) (x, z) :=
      ⟨Eventually.of_forall fun _ => asComplex_smooth hm.contDiffAt,
        Eventually.of_forall fun _ => Complex.conj_ofReal _,
        (mixed_germ h _ _).trans (hn.2.2.trans (h.symm.fun_comp Complex.exp))⟩
    have he' : residual J₄ m u v (x, z) = residual J₄ n u v (x, z) :=
      congrArg Complex.im (geo_germ h Z₄ (basePair J₄ u) (basePair J₄ v)).self_of_nhds
    rw [← he']
    exact coefficient_square J₄ hm _ _ _ hs
  have h₁ := l ha' ea hq
  have h₂ := l hb' eb hr
  have h₃ : a (x, z) = b (x, z) := by
    have h := hh.self_of_nhds
    rw [Function.comp_apply, T.fibre z hz] at h
    exact h
  rw [shifted_square σ ha h₀ ha' hb' hh, h₃] at h₁
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) (h₁.symm.trans h₂)

end

/- The residual at a moving cusp can be computed in the centered coordinates. -/
section
local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


theorem fibre_residual_centred (σ : Model d₄ → ℂ)
    (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (ho : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p)
    (u v : Model d₄) :
    ∀ᶠ w : ℂ in 𝓝 0, w ≠ 0 → residual J₄ φ₄ u v (x, w) =
      residual J₄ (centredLog N₄ hx S k σ) u v (x, w) := by
  have h₀ : (0 : ℂ) ∈ ball 0 (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have hm := centred_metric N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  have hn := leaf_regular_near N₄ U₄ hx S k (fun _ _ _ => rfl) h₀
  have ht : Tendsto (fun t : ℂ => (x, t)) (𝓝 0) (𝓝 (x, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hm.eventually_nhds, ht.eventually hn.eventually_nhds,
    ht.eventually ho.eventually_nhds] with w hw hw' hq hne
  have he : ∀ᶠ p in 𝓝 (x, w), p.2 ≠ 0 :=
    (continuous_snd.tendsto (x, w)).eventually (isOpen_compl_singleton.eventually_mem
      (show w ∈ ({0} : Set ℂ)ᶜ from hne))
  have h' : ∀ᶠ p in 𝓝 (x, w), p.2 ≠ σ p.1 := by
    have hh : ContinuousAt (fun t : B => t.2 - σ t.1) (x, w) :=
      continuousAt_snd.sub (ha.continuousAt.comp continuousAt_fst)
    exact (hh.eventually_ne (sub_ne_zero.mpr (show w ≠ σ x by rwa [hz]))).mono
      fun _ h => sub_ne_zero.mp h
  have hg := (h'.mp hq).eventually_nhds.mp hw'
  have hs := he.mp hw
  have hf := hs.mono fun _ h => h.1
  symm
  apply residual_shift ha hz hf (hg.mono fun _ h => h.1) _ hg.self_of_nhds.2
  · filter_upwards [he] with p hp
    rw [centredLog, ite_eq_right hp]
    rfl
  refine ⟨hf.mono fun _ h => asComplex_smooth h,
    Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
  filter_upwards [hf.eventually_nhds, hs] with y hy hy'
  exact frozen_identity hy hy'.2.choose_spec

end

/- Regularity on the actual marked family of stable curves away from marked points. -/
section
open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


theorem fibre_smooth_residual (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (b c : Model d₄) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (F₄ b c) w ∧
      ContDiffAt ℝ ∞ (fun t => φ₄ (x, t)) w := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz)
  have ht : Tendsto (fun t : ℂ => (x, t)) (𝓝 z) (𝓝 (x, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hs] with w hw
  have hp : ContDiffAt ℝ ∞ (fun t : ℂ => (x, t)) w :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ⟨(residual_regular J₄ hw.1 b c).comp w hp, hw.1.comp w hp⟩

theorem fibre_off_residual (b c : Model d₄) (z : ℂ)
    (hz : z ∈ tsupport (S.weight k k)) (hn : z ≠ 0) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (F₄ b c) w ∧
      ContDiffAt ℝ ∞ (fun t => φ₄ (x, t)) w := by
  have he := S.weight_inner k hz
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le he)
  exact fibre_smooth_residual hx S k he (fun t h => hn ((S.patch k).isolated z hd t h)) b c

end

/- Local integrability of the marked stable residual, including all moving sections. -/
section
open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


theorem fibre_local_mass (b c : Model d₄) :
    (∃ t > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (F₄ b c) z) (ball (0 : ℂ) t)) ∧
    (∃ t > 0, IntegrableOn (fun z => Real.exp (φ₄ (x, z)) * (F₄ b c) z) (ball (0 : ℂ) t)) := by
  by_cases hm : ∀ t, (S.disk k).point 0 ≠ (Y).prestable.marks t
  · have h := fibre_smooth_residual hx S k (mem_ball_self (S.disk k).small.pos) hm b c
    exact mass_regular (h.mono fun _ hp => hp.1.continuousAt)
      (h.mono fun _ hp => hp.2.continuousAt)
  push Not at hm
  obtain ⟨t, hm⟩ := hm
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t hm
  let u := centredLog N₄ hx S k σ
  have hc := centred_cusp N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he
  have hd := centred_metric N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  have h : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 →
      ContDiffAt ℝ ∞ u p ∧ Equation Z₄ (asComplex u) p := by
    filter_upwards [hd.eventually_nhds] with p hp hn
    have hi : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
      (continuous_snd.tendsto p).eventually (eventually_ne_nhds hn)
    have hs := hi.mp hp
    have ht := hs.mono fun _ h => h.1
    refine ⟨ht.self_of_nhds, ht.mono fun _ h => asComplex_smooth h, Eventually.of_forall
      (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [ht.eventually_nhds, hs] with y hy hy'
    exact frozen_identity hy hy'.2.choose_spec
  obtain ⟨R, hR, hu, hD⟩ := cusp_radii (u := u) hc h
  obtain ⟨hi, hj⟩ := residual_mass J₄ hR hu hD b c
  have hs := fibre_residual_centred hx S k σ ha hz ho b c
  refine ⟨mass_congr hi ?_, mass_congr hj ?_⟩
  · filter_upwards [hs] with z he' hn
    exact congrArg ((radialScale z)⁻¹ * ·) (he' hn)
  filter_upwards [hs] with z he' hn
  have hφ : u (x,z) = φ₄ (x,z) := by
    simp [u, centredLog, hz, hn]
  rw [hφ, ← he' hn]
  rfl

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
