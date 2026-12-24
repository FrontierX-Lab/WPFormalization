import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspWedgeConvergence

/-! Base derivatives commute with clipping in the centred fibre variable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


variable {t l : E × ℂ → ℝ} (J : E →L[ℝ] E)
local notation "JJ" => prodJ J
local notation "hH" i:max j:max z:max => hessian (JJ) u (hor i) (hor j) (a,z)
local notation "hV" i:max j:max z:max => hessian (JJ) u (hor i) (ver E j) (a,z)
local notation "C" => ball a r


local notation "o" => (a, (0 : ℂ))
local notation "L" => logControl (fun z => u (a, z))
local notation "cut" n:max => (fun p : E × ℂ => annulus ((n : ℝ) + 1) (Prod.snd p))


local notation "AA" => ver E 1
local notation "BB" => ver E Complex.I
local notation "vol" z:max => cost z * L z
local notation "ddA" n:max z:max => hessian (JJ) (cut n) AA BB (a,z)


variable {p : E × ℂ} {n : ℕ} {G M : ℝ}
local notation "Q" => (4 * π)⁻¹


variable {m : ℂ → ℝ}
local notation "tail" n:max => (1 - cut n)

theorem cut_base_zero (n : ℕ) (b : E) (p : E × ℂ) : dir (hor b) (tail n) p = 0 := by
  have hc := congrFun (cut_horizontal n b) p
  have h' : DifferentiableAt ℝ (1 : E × ℂ → ℝ) p := differentiableAt_const _
  unfold dir
  rw [fderiv_sub h' ((cut_smooth n).differentiable (by simp) p)]
  simp [show fderiv ℝ (cut n) p (hor b) = 0 from hc]

theorem iterated_base_congr (h : u =ᶠ[𝓝 p] v) (bs : List E) :
    iteratedBase bs u =ᶠ[𝓝 p] iteratedBase bs v := by
  induction bs generalizing u v with
  | nil => exact h
  | cons b bs ih =>
    exact ih (u := baseDir b u) (v := baseDir b v)
      (h.eventuallyEq_nhds.mono fun _ hq =>
        congrArg (fun f : (E × ℂ) →L[ℝ] ℝ => f (b, 0)) (hq.fderiv_eq (𝕜 := ℝ)))

theorem complementary_iterate (h : ∀ n, Envelope a r m n u) {y : E}
    (hy : y ∈ C) (hz : z ∈ D r) (hn : z ≠ 0) (n : ℕ) (bs : List E) :
    iteratedBase bs (tail n * u) =ᶠ[𝓝 (y, z)] tail n * iteratedBase bs u := by
  induction bs generalizing u with
  | nil => exact EventuallyEq.rfl
  | cons b bs ih =>
    have he : baseDir b (tail n * u) =ᶠ[𝓝 (y, z)] tail n * baseDir b u := by
      filter_upwards [(h 0).near hy hz hn] with p hp
      have hd : ContDiff ℝ ∞ (tail n) := contDiff_const.sub (cut_smooth n)
      have hh : fderiv ℝ (tail n) p (b, 0) = 0 := cut_base_zero n b p
      simp [baseDir, dir, (((hd.differentiable (by simp)) p).hasFDerivAt.mul hp.hasFDerivAt).fderiv,
        hh]
    exact (iterated_base_congr he bs).trans
      (ih (u := baseDir b u) (fun j => (h (j + 1)).base b))

theorem complementary_bound [FiniteDimensional ℝ E] (h : ∀ n, Envelope a r m n u)
    (n k : ℕ) : Envelope a r m k (tail n * u) := by
  have hd : ContDiff ℝ ∞ (tail n) := contDiff_const.sub (cut_smooth n)
  have hh := (smooth_bound (u := (tail n)) (a := a) (r := r)
    (fun _ _ => hd.contDiffAt) k).mul (h k)
  rwa [one_mul] at hh


variable [FiniteDimensional ℝ E]

theorem complementary_limit (h : ∀ n, Envelope a r m n u) (hi : IntegrableOn m (D r))
    {y : E} (hy : y ∈ C) (bs : List E) :
    Tendsto (fun n : ℕ => iteratedDirection bs (diskPush r (tail n * u)) y) atTop (𝓝 0) := by
  let F := fun (n : ℕ) z => iteratedBase bs (tail n * u) (y, z)
  have hh := Envelope.iterate (n := 0) bs (h (0 + bs.length))
  obtain ⟨A, _, hA⟩ := hh.estimate
  have hs : ∀ z ∈ D r, z ≠ 0 →
      (∀ n, ContinuousAt (F n) z ∧ ‖F n z‖ ≤ A * ‖m z‖) ∧
      Tendsto (fun n => F n z) atTop (𝓝 0) := by
    intro z hz hn
    have he (n) : F n z = (1 - annulus ((n : ℝ) + 1) z) * iteratedBase bs u (y, z) :=
      (complementary_iterate h hy hz hn n bs).self_of_nhds
    constructor
    · intro n
      have hm := Envelope.iterate (n := 0) bs (complementary_bound h n (0 + bs.length))
      refine ⟨(hm.smooth _ hy _ hz hn).continuousAt.comp (f := fun w => (y, w))
        (continuousAt_const.prodMk continuousAt_id), ?_⟩
      rw [he, norm_mul]
      have hp := annulus_range ((n : ℝ) + 1) z
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]
        exact sub_le_self _ hp.1)).trans (hA y hy z hz hn)
    apply tendsto_const_nhds.congr'
    filter_upwards [annulus_eventually hn] with n hn'
    rw [he, hn'.self_of_nhds, Pi.one_apply, sub_self, zero_mul]
  have hg : IntegrableOn (fun z => A * ‖m z‖) (D r) := hi.norm.const_mul A
  refine (disk_limit (F := F) hg hs).2.congr' (Eventually.of_forall fun n => ?_)
  exact (disk_iterated (complementary_bound h n) hi bs hy).symm

theorem complementary_hessian (h : ∀ n, Envelope a r m n u) (hi : IntegrableOn m (D r))
    {y : E} (hy : y ∈ C) (b c : E) :
    Tendsto (fun n : ℕ => hessian J (diskPush r (tail n * u)) b c y) atTop (𝓝 0) := by
  have H := ((complementary_limit h hi hy [J c, b]).sub
    (complementary_limit h hi hy [J b, c])).const_mul ((4 * π)⁻¹)
  rw [sub_zero, mul_zero] at H
  exact H

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
