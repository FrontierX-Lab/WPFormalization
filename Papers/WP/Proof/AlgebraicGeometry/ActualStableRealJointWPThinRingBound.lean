import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinSites

/-! The two boundary circles bound the marked annulus uniformly in the smoothing. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

open Extension

structure RingChart (r : ℝ) (p : ℂ) : Prop where
  pos : 0 < r
  level : A.level = Real.log (r * Real.exp 1)
  ordinary : tube R A r p
  centre : p = 0 → disk_read R A 0 ∧ ∃ i, A.value 0 = Surface.marked hr i
  flat : ∀ w ∈ ringSet r p, site R (A.value w) ∉ activeCurvature hr μ

variable {r : ℝ} {p : ℂ} (h : RingChart μ R A r p)

include h in
theorem ring_frame (w : ℂ) (hw : w ∈ ringSet r p) :
    removable (profile μ U R A) w := by
  by_cases hn : w = 0
  · subst w
    have he : ‖p‖ ≤ r * ‖(0 : ℂ)‖ := hw.2
    rw [norm_zero,mul_zero] at he
    have he := norm_eq_zero.mp (le_antisymm he (norm_nonneg p))
    exact site_profile μ U R A (h.centre he).1 (h.flat 0 hw)
      (iff_of_true rfl (h.centre he).2)
  obtain ⟨hd,ho⟩ := tube_ring R A h.ordinary h.pos hw hn
  exact site_profile μ U R A hd (h.flat w hw) (iff_of_false hn (not_exists.mpr ho))

include h in
theorem ring_bound {b : ℝ}
    (hb : ∀ w ∈ ringSet r p, ‖w‖ = r ∨ ‖p / w‖ = r → ratio μ U R (A.value w) ≤ b) :
    ∀ w ∈ ringSet r p, w ≠ 0 → profile μ U R A w ≤ b + Real.log 8 := by
  apply removable_bound (ringSet_compact _ _) (ring_frame μ U R A h)
  intro w hw hn
  have hne := ringSet_ne_zero h.pos hw hn
  exact ⟨hne,profile_edge μ U R A h.ordinary h.pos hw hne
    (hb w hw (ringSet_edges h.pos hw hn))⟩

include h in
theorem ring_covers {b : ℝ}
    (hb : ∀ w ∈ ringSet r p, ‖w‖ = r ∨ ‖p / w‖ = r → ratio μ U R (A.value w) ≤ b)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) D.disk.r) (he : D.disk.point z = (A.value w).point)
    (hn : w ≠ 0) (hw : ‖w‖ ≤ r) (hp : ‖p / w‖ ≤ ‖w‖) :
    covers μ U R A (Real.exp (b + Real.log 8)) D z := by
  have hs : w ∈ ringSet r p := by
    refine ⟨mem_closedBall_zero_iff.mpr hw,?_⟩
    have hg := hp.trans hw
    rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at hg
  obtain ⟨hd,ho⟩ := tube_ring R A h.ordinary h.pos hs hn
  obtain ⟨hv,ha,_,hg⟩ := read_at R D A hd hz he
  refine ⟨ha,hv.trans_ne hn,?_,hg,?_,
    (profile_le μ U R D A _ hd hn hz he ho).mp (ring_bound μ U R A h hb w hs hn)⟩
  · rw [hv]
    exact read_regular R A hd
  · rw [hv]
    have ht : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    exact ordinary_of_annular R A hn (hw.trans_lt (lt_mul_of_one_lt_right h.pos ht)) hp
      h.level fun w' hh => ⟨read_regular R A (h.ordinary w' hh).1,(h.ordinary w' hh).2⟩

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
