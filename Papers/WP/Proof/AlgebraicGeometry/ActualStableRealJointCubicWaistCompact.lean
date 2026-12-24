import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCoreMajorant

/-! Sum the local integrable bounds over a finite cover of the actual compact core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)





theorem waist_uniform_core (ε : ℝ) (l : b₀)
    (h : ∀ x ∈ K.compactCore l, ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧
      (∀ y, 0 ≤ b y) ∧ ∀ᶠ y in 𝓝 x, y ∈ interior hr (i₀ l) →
        ∀ s : ℝ, 0 < s → s < δ → ‖K.bandDefect ε s l y‖ ≤ b y) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ y ∈ K.compactCore l, y ∈ interior hr (i₀ l) → ‖K.bandDefect ε s l y‖ ≤ b y := by
  classical
  choose δ b hd hi hn hh using fun p : K.compactCore l => h p p.property
  obtain ⟨T,hT⟩ := (K.core_compact l).elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  refine ⟨fun y => ∑ p ∈ T, b p y,integrable_finsetSum _ fun p _ => hi p,
    fun y => Finset.sum_nonneg fun p _ => hn p y,?_⟩
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ T, s < δ p :=
    (eventually_all_finset T).mpr fun p _ =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd p))
  filter_upwards [self_mem_nhdsWithin,hδ] with s hs hd' y hy hI
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨hp,hpy⟩ := Set.mem_iUnion.mp hp
  exact (hpy hI s hs (hd' p hp)).trans
    (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
