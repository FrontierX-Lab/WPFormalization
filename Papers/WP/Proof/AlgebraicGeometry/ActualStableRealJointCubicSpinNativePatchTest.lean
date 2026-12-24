import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowNull

/-! Evaluate the actual fibre Hessian against a vertical vector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => markedMetric h₄
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "K₄" => prodJ J₄
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "w₄" => leafWeight N₄ h₀ S k
local notation "Λ" f:max u:max => Liouville.lift Z₄ (basePair J₄ u) (asComplex f)
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

theorem spin_leaf_regular (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    (∀ᶠ p in 𝓝 (x,z), ContDiffAt ℝ ∞ φ₄ p) ∧ Equation Z₄ (asComplex φ₄) (x,z) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection h₀ S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ h₀ D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ h₀ S k (fun _ _ _ => rfl) hz)
  exact ⟨hs.mono fun _ h => h.1,hs.self_of_nhds.2⟩

theorem spin_patch_test (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) (a b : ℂ) :
    hessian K₄ w₄ (v,a) (ver (Model d₄) b) (x,z) =
      -((conj b * ((a - (Λ φ₄ v) (x,z)) * area (asComplex φ₄) (x,z))).im / π) := by
  obtain ⟨hs,he⟩ := spin_leaf_regular hr hx S k hz ho
  obtain ⟨f,hf,hg⟩ := extend_germ hs
  have hc : asComplex f =ᶠ[𝓝 (x, z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
  have hq : Equation Z₄ (asComplex f) (x, z) := by
    refine ⟨Eventually.of_forall fun _ => asComplex_smooth hf.contDiffAt,
      Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [he.2.2, mixed_germ hc Z₄ Z₄, hc] with p hp ht hp'
    rw [ht, hp, Liouville.area, Liouville.area, hp']
  rw [fibre_hessian h₀ S k hz ho,← leaf_hessian_germ hg,vertical_test hf hq,
    (lift_germ hc Z₄ (basePair J₄ v)).self_of_nhds]
  simp only [Liouville.area,hc.self_of_nhds]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
