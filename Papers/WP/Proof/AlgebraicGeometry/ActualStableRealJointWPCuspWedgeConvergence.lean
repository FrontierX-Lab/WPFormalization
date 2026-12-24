import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspWedgeMajorant

/-! Absolute integrability and convergence of the total error on every small disk. -/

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
  ((Wz (cut n * t) l z + Wz (cut n * t) v z) - (cut n) (a,z) * (Wz t l z + Wz t v z))


local notation "At" i:max j:max z:max => hessian JJ l i j (a, z)
local notation "Bt" i:max j:max z:max => hessian JJ v i j (a, z)


theorem wedge_convergence
    (hl : ∀ᶠ p in 𝓝 (o), ContDiffAt ℝ ∞ l p)
    (hs : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 → ContDiffAt ℝ ∞ t p ∧ ContDiffAt ℝ ∞ v p)
    (hc : ∃ R > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ G : ℂ → ℝ, IntegrableOn G (D R) ∧
      ∀ z ∈ D R, z ≠ 0 → 0 ≤ G z ∧
        ‖hessian (JJ) v (hor b) (hor c) (a, z)‖ ≤ M ∧
        ‖dir (hor b) t (a, z)‖ ≤ M ∧ ‖dir (hor c) t (a, z)‖ ≤ M ∧
        ∀ d : ℂ, d = 1 ∨ d = Complex.I →
          (hessian (JJ) v (hor b) (ver E d) (a, z)) ^ 2 ≤ G z ∧
          (hessian (JJ) v (hor c) (ver E d) (a, z)) ^ 2 ≤ G z ∧
          (dir (ver E d) t (a, z)) ^ 2 ≤ G z ∧
          ∀ n : ℕ, (dir (ver E d) (cut n) (a, z)) ^ 2 ≤ G z ∧
            ‖hessian (JJ) (cut n) AA BB (a, z)‖ * ‖t (a, z)‖ ≤ G z)
    (hr : ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      ‖dir J₁ t (a, z)‖ ≤ P ∧ ‖dir J₂ t (a, z)‖ ≤ P) :
    ∃ R > 0, ∀ r > 0, r ≤ R →
      (∀ n : ℕ, IntegrableOn (fun z => Fn n z) (D r)) ∧
      Tendsto (fun n : ℕ => ∫ z in D r, Fn n z) atTop (𝓝 0) := by
  obtain ⟨T, hT, M, hm, G, hi, hG⟩ := hc
  obtain ⟨P, hp, hP⟩ := hr
  obtain ⟨N, hn, hN⟩ := reference_bounds J (b := b) (c := c) hl.self_of_nhds
  have ht : Tendsto (fun z => (a, z)) (𝓝 (0 : ℂ)) (𝓝 (o)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D T := closedBall_mem_nhds _ hT
  obtain ⟨R, hR, H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hb.and
    (hP.and (hN.and ((ht.eventually hl).and (ht.eventually hs.eventually_nhds)))))
  refine ⟨R, hR, ?_⟩
  intro r _ hr
  have hc : IntegrableOn (fun _ : ℂ => N) (D T) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have hg : IntegrableOn (fun z => 26 * (G z + N) * (M + N + P)) (D r) :=
    IntegrableOn.mono_set (((hi.add hc).const_mul 26).mul_const (M + N + P)) fun _ hz =>
      (H (closedBall_subset_closedBall hr hz)).1
  refine disk_limit (F := fun n z => Fn n z) hg ?_
  intro z hz hz'
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := H (closedBall_subset_closedBall hr hz)
  have h₅ : ∀ᶠ p in 𝓝 (a, z), ContDiffAt ℝ ∞ t p ∧ ContDiffAt ℝ ∞ v p :=
    ((continuous_snd.tendsto (a, z)).eventually (eventually_ne_nhds hz')).mp h₄
  refine ⟨?_, error_limit J hz'⟩
  intro n
  exact ⟨error_continuous J h₅.self_of_nhds.1 h₃ h₅.self_of_nhds.2,
    double_wedge_bound J hm hn hp (h₅.mono fun _ h => h.1) h₂ (h₁ hz') (hG z h₀ hz') n⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
