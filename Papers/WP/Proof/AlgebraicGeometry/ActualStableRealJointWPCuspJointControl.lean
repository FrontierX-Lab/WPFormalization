import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDirectionalControl

/-! A common disk and a single majorant in both vertical directions. -/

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


variable [FiniteDimensional ℝ E]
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


theorem joint_control (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ C, CompleteDisk r (fun z => u (y, z)))
    (hg : ∀ᶠ p in 𝓝 (o), ContDiffAt ℝ ∞ l p)
    (he : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 → t =ᶠ[𝓝 p] verticalLog u + l)
    (hv : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 → ∀ b c, hessian (JJ) v b c p = -hessian (JJ) u b c p)
    (b c : E) :
    ∃ R > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ G : ℂ → ℝ, IntegrableOn G (D R) ∧
      ∀ z ∈ D R, z ≠ 0 → 0 ≤ G z ∧
        ‖hessian (JJ) v (hor b) (hor c) (a,z)‖ ≤ M ∧
        ‖dir (hor b) t (a,z)‖ ≤ M ∧ ‖dir (hor c) t (a,z)‖ ≤ M ∧
        ∀ d : ℂ, d = 1 ∨ d = Complex.I →
          (hessian (JJ) v (hor b) (ver E d) (a,z))^2 ≤ G z ∧
          (hessian (JJ) v (hor c) (ver E d) (a,z))^2 ≤ G z ∧
          (dir (ver E d) t (a,z))^2 ≤ G z ∧
          ∀ n : ℕ, (dir (ver E d) (cut n) (a,z))^2 ≤ G z ∧
            ‖hessian (JJ) (cut n) AA BB (a,z)‖ * ‖t (a,z)‖ ≤ G z := by
  obtain ⟨F, hi, hF⟩ := directional_control J hr hu hc hg he b c 1 (norm_one (α := ℂ))
  obtain ⟨G, hj, hG⟩ := directional_control J hr hu hc hg he b c Complex.I Complex.norm_I
  obtain ⟨s, hs, h⟩ := add_mass hi hj
  obtain ⟨A, ha, hA⟩ := horizontal_levi J hr hu hc b c
  obtain ⟨N, hn, hN⟩ := ratio_bound hr hu hc hg he b 1
  obtain ⟨P, hp, hP⟩ := ratio_bound hr hu hc hg he c 1
  have ht : Tendsto (fun z => (a,z)) (𝓝 (0 : ℂ)) (𝓝 (o)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) s := ball_mem_nhds 0 hs
  have hdisk : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ closedBall (0 : ℂ) r := closedBall_mem_nhds 0 hr
  obtain ⟨R, hR, hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hball.and
      (hF.and (hG.and (hN.and (hP.and ((ht.eventually hv).and hdisk))))))
  refine ⟨R, hR, A + N + P, by positivity, _, h.mono_set fun _ hz => (hR' hz).1, ?_⟩
  intro z hz hne
  obtain ⟨_, hf, hg', hN', hP', hv', hr'⟩ := hR' hz
  have h₁ : F z ≤ F z + G z := le_add_of_nonneg_right (hg' hne).1
  have h₂ : G z ≤ F z + G z := le_add_of_nonneg_left (hf hne).1
  refine ⟨add_nonneg (hf hne).1 (hg' hne).1, ?_,
    (hN' hne).2.1.trans (by linarith), (hP' hne).2.1.trans (by linarith), ?_⟩
  · rw [hv' hne, norm_neg]
    exact (hA z hr' hne).trans (by linarith)
  intro d hd
  rw [hv' hne, hv' hne (hor c), neg_sq, neg_sq]
  rcases hd with rfl | rfl
  · obtain ⟨_, h₃, h₄, h₅, h₆⟩ := hf hne
    exact ⟨h₃.trans h₁, h₄.trans h₁, h₅.trans h₁,
      fun n => ⟨(h₆ n).1.trans h₁, (h₆ n).2.trans h₁⟩⟩
  obtain ⟨_, h₃, h₄, h₅, h₆⟩ := hg' hne
  exact ⟨h₃.trans h₂, h₄.trans h₂, h₅.trans h₂,
    fun n => ⟨(h₆ n).1.trans h₂, (h₆ n).2.trans h₂⟩⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
