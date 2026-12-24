import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGeoBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBaseEnergy

/-! The squared mixed derivative has finite mass on a transverse disk. -/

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


variable {p : E × ℂ}
local notation "Z₀" => (ver E 1, ver E Complex.I)

variable (J : E →L[ℝ] E)
local notation "m" x:max y:max => mixed x y (asComplex u)
local notation "b₀" b:max => basePair J b

theorem dominated_mass (hg : ∃ t > 0, IntegrableOn g (ball (0 : ℂ) t))
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ContinuousAt f z ∧ ‖f z‖ ≤ g z) :
    ∃ t > 0, IntegrableOn f (ball (0 : ℂ) t) := by
  obtain ⟨t, ht, hg⟩ := hg
  obtain ⟨s, hs, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.and (ball_mem_nhds 0 ht))
  have hm : IntegrableOn f (D s) := by
    refine (hg.mono_set fun z hz => (h hz).2).mono'
      (disk_measurable fun z hz hn => ((h hz).1 hn).1) ?_
    filter_upwards [disk_ae s] with z hz
    exact ((h hz.1).1 hz.2).2
  exact ⟨s, hs, hm.mono_set ball_subset_closedBall⟩

theorem add_mass (hf : ∃ t > 0, IntegrableOn f (ball (0 : ℂ) t))
    (hg : ∃ t > 0, IntegrableOn g (ball (0 : ℂ) t)) :
    ∃ t > 0, IntegrableOn (fun z => f z + g z) (ball (0 : ℂ) t) := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  exact ⟨min s t, lt_min hs ht, (hf.mono_set (ball_subset_ball (min_le_left _ _))).add
    (hg.mono_set (ball_subset_ball (min_le_right _ _)))⟩

theorem mixed_mass [FiniteDimensional ℝ E] (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b : E) :
    ∃ t > 0, IntegrableOn (fun z => ‖(m Z₀ (b₀ b)) (a, z)‖ ^ 2) (ball (0 : ℂ) t) := by
  obtain ⟨s, hs, he⟩ := base_energy hr hu hc b
  obtain ⟨t, ht, hj⟩ := base_energy hr hu hc (J b)
  have h (i) : ∃ t > 0, IntegrableOn
      (fun z => (dir (ver E i) (baseDir b u) (a,z)) ^ 2) (ball (0 : ℂ) t) :=
    ⟨s, hs, he i⟩
  have h' (i) : ∃ t > 0, IntegrableOn
      (fun z => (dir (ver E i) (baseDir (J b) u) (a,z)) ^ 2) (ball (0 : ℂ) t) :=
    ⟨t, ht, hj i⟩
  refine dominated_mass (add_mass (add_mass (h 1) (h' Complex.I))
    (add_mass (h' 1) (h Complex.I))) ?_
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz hn
  have hq := hu _ (mem_closedBall_self hr.le) _ hz hn
  have hf := (mixed_smooth (asComplex_smooth hq.self_of_nhds) Z₀ (b₀ b)).continuousAt
  refine ⟨(hf.comp (f := fun w => (a, w))
    (continuousAt_const.prodMk continuousAt_id)).norm.pow 2, ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact mixed_square_bound hq _ _ _ _

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
