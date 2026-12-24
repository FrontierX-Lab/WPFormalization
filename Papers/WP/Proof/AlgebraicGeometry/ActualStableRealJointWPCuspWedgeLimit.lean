import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspWedgeError

/-! Regularity and pointwise disappearance of the annular wedge error. -/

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
local notation "hH" i:max j:max z:max => hessian (JJ) u (hor i) (hor j) (a, z)
local notation "hV" i:max j:max z:max => hessian (JJ) u (hor i) (ver E j) (a, z)
local notation "C" => ball a r


local notation "o" => (a, (0 : ℂ))
local notation "L" => logControl (fun z => u (a, z))
local notation "cut" n:max => (fun p : E × ℂ => annulus ((n : ℝ) + 1) (Prod.snd p))


local notation "AA" => ver E 1
local notation "BB" => ver E Complex.I
local notation "vol" z:max => cost z * L z
local notation "ddA" n:max z:max => hessian (JJ) (cut n) AA BB (a, z)


variable {p : E × ℂ} {n : ℕ} {G M : ℝ}
local notation "Q" => (4 * π)⁻¹


local notation "δH" w:max y:max =>
  hessian JJ (cut n * t) w y p - (cut n) p * hessian JJ t w y p
local notation "DA" i:max => dir i (cut n) p
local notation "DR" i:max => dir i t p

variable {b c : E}
local notation "b₁" => hor b
local notation "b₂" => hor c
local notation "J₁" => hor (J b)
local notation "J₂" => hor (J c)
local notation "HH" f:max => hessian JJ f
local notation "W" g:max f:max => twoTwo (HH g) (HH f) b₁ b₂ AA BB p

local notation "Wz" g:max f:max z:max => twoTwo (HH g) (HH f) b₁ b₂ AA BB (a, z)
local notation "Fn" n:max z:max =>
  ((Wz (cut n * t) l z + Wz (cut n * t) v z) - (cut n) (a, z) * (Wz t l z + Wz t v z))


theorem two_regular (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (twoTwo (HH u) (HH v) b₁ b₂ AA BB) p := by
  have hh {g : E × ℂ → ℝ} (h : ContDiffAt ℝ ∞ g p) (i j : E × ℂ) :
      ContDiffAt ℝ ∞ ((HH g) i j) p :=
    contDiffAt_const.mul ((smooth_direction (smooth_direction h _) _).sub
      (smooth_direction (smooth_direction h _) _))
  have he (i j k m) := (hh hu i j).mul (hh hv k m)
  exact (((((he _ _ _ _).sub (he _ _ _ _)).add (he _ _ _ _)).add (he _ _ _ _)).sub
    (he _ _ _ _)).add (he _ _ _ _)

theorem error_continuous (ht : ContDiffAt ℝ ∞ t (a, z)) (hl : ContDiffAt ℝ ∞ l (a, z))
    (hv : ContDiffAt ℝ ∞ v (a, z)) :
    ContinuousAt (fun z => Fn n z) z := by
  have hq := (cut_smooth n).contDiffAt (x := (a, z))
  have hw := hq.mul ht
  have hs := (continuousAt_const (y := a)).prodMk (continuousAt_id (x := z))
  have he {u v : E × ℂ → ℝ} (hu : ContDiffAt ℝ ∞ u (a, z))
      (hv : ContDiffAt ℝ ∞ v (a, z)) :=
    (two_regular (b := b) (c := c) J hu hv).continuousAt.comp hs
  exact ((he hw hl).add (he hw hv)).sub
    ((hq.continuousAt.comp hs).mul ((he ht hl).add (he ht hv)))

theorem error_limit (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => Fn n z) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [annulus_eventually hz] with n hn
  have he : (cut n) =ᶠ[𝓝 (a, z)] 1 := hn.comp_tendsto
    (continuous_snd.tendsto (a, z))
  have he' : (cut n) * t =ᶠ[𝓝 (a, z)] t := by
    simpa only [one_mul] using he.mul (EventuallyEq.rfl (f := t))
  have hh (v) : Wz (cut n * t) v z = Wz t v z := by
    simp only [twoTwo, Drop.leaf_hessian_germ he']
  rw [hh, hh, hn.self_of_nhds, Pi.one_apply, one_mul, sub_self]


theorem disk_limit {F : ℕ → ℂ → ℝ} (hi : IntegrableOn g (D r))
    (hs : ∀ z ∈ D r, z ≠ 0 →
      (∀ n, ContinuousAt (F n) z ∧ ‖F n z‖ ≤ g z) ∧ Tendsto (fun n => F n z) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (F n) (D r)) ∧ Tendsto (fun n => ∫ z in D r, F n z) atTop (𝓝 0) := by
  have hm (n) : AEStronglyMeasurable (F n) (volume.restrict (D r)) :=
    disk_measurable fun z hz hn => ((hs z hz hn).1 n).1
  have hb (n) : ∀ᵐ z ∂volume.restrict (D r), ‖F n z‖ ≤ g z := by
    filter_upwards [disk_ae r] with z hz
    exact ((hs z hz.1 hz.2).1 n).2
  refine ⟨fun n => hi.mono' (hm n) (hb n), ?_⟩
  have hl : ∀ᵐ z ∂volume.restrict (D r), Tendsto (fun n => F n z) atTop (𝓝 0) := by
    filter_upwards [disk_ae r] with z hz
    exact (hs z hz.1 hz.2).2
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => 0) g hm hi hb hl

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
