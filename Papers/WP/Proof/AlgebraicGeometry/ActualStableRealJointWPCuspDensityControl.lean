import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDiskSmooth

/-! A single integrable function controls every base derivative of the actual density. -/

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

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r

theorem Envelope.iterate (bs : List E) (h : Envelope a r m (n + bs.length) u) :
    Envelope a r m n (iteratedBase bs u) := by
  induction bs generalizing u with
  | nil => exact h
  | cons b bs ih =>
    change Envelope a r m (n + bs.length + 1) u at h
    exact ih (h.base b)

variable [FiniteDimensional ℝ E] {P W χ : E × ℂ → ℝ}
local notation "o" => (a, (0 : ℂ))
local notation "total" => fun p : E × ℂ => χ p * (v p * (W p + Real.exp (u p) / π))
local notation "anchor" => fun z : ℂ => u (a, z)
local notation "major" => logControl (anchor) * areaControl (anchor)

theorem front_control (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ U, CompleteDisk r (fun z => u (y, z)))
    (hp : ∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ P p)
    (he : ∀ y ∈ U, ∀ z ∈ D r, z ≠ 0 → v =ᶠ[𝓝 (y, z)] verticalLog u + P)
    (hw : ∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ W p)
    (hχ : ∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) (n : ℕ) :
    Envelope a r (major) n (total) := by
  have hv := family_varies hr hu hc
  have hj := all_base_jets hr hu hc
  have hl := (vertical_bound hr hu hv hj n).add ((smooth_bound hp n).mono (log_one _))
  have ht := hl.congr fun y hy z hz hn => (he y hy z hz hn).symm
  let c : E × ℂ → ℝ := fun _ => π⁻¹
  have hk := smooth_bound (u := c) (a := a) (r := r)
    (fun _ _ => contDiffAt_const) n
  have ha := (area_bound hr hu hv hj n).mul hk
  rw [mul_one] at ha
  have h := (smooth_bound hχ n).mul
    (ht.mul (((smooth_bound hw n).mono (area_one _)).add ha))
  rw [one_mul] at h
  refine h.congr ?_
  intro y hy z hz hn
  filter_upwards with p
  simp only [Pi.mul_apply, Pi.add_apply, div_eq_mul_inv, c]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
