import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedArrows

/-! A smooth compact cutoff supported on any open set meeting all orbits of a compact quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
namespace Weighted

variable {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}


structure Action (D : Set ℂ) (δ : G → ℂ → ℂ) : Prop where
  openSet : IsOpen D
  inside : ∀ g z, z ∈ D → δ g z ∈ D
  unit : ∀ z ∈ D, δ 1 z = z
  mul : ∀ g h z, z ∈ D → δ (g*h) z = δ g (δ h z)
  smooth : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (δ g) z
  proper : ∀ K L : Set ℂ, IsCompact K → K ⊆ D → IsCompact L → L ⊆ D →
    {g | (δ g '' K ∩ L).Nonempty}.Finite

theorem compact_seed {X : Type} [TopologicalSpace X] [CompactSpace X] (p : ℂ → X)
    (hp : ∀ V : Set ℂ, IsOpen V → V ⊆ D → IsOpen (p '' V))
    {U : Set ℂ} (ho : IsOpen U) (hd : U ⊆ D) (hu : ∀ x : X, ∃ z ∈ U, p z = x) :
    ∃ b : ℂ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ z, 0 ≤ b z) ∧ ∀ x : X, ∃ z ∈ U, p z = x ∧ 0 < b z := by
  choose z hz he using hu
  choose r hr hB using fun x => Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hz x))
  let V (x : X) := ball (z x) (r x)
  have hs (x : X) : V x ⊆ U := ball_subset_closedBall.trans (hB x)
  obtain ⟨S,hS⟩ := (isCompact_univ (X := X)).elim_finite_subcover (fun x => p '' V x)
    (fun x => hp _ isOpen_ball ((hs x).trans hd))
    (fun x _ => mem_iUnion.mpr ⟨x,z x,mem_ball_self (hr x),he x⟩)
  let V₀ := ⋃ x ∈ S, V x
  let K := ⋃ x ∈ S, closedBall (z x) (r x)
  have hk : IsCompact K := S.finite_toSet.isCompact_biUnion (fun x _ => isCompact_closedBall _ _)
  have hsub : K ⊆ U := iUnion₂_subset fun x _ => hB x
  have hv : IsOpen V₀ := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨b,hb,hc,hb'⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  have ht : tsupport b ⊆ K := by
    apply closure_minimal _ hk.isClosed
    rw [hb]
    exact iUnion₂_mono fun _ _ => ball_subset_closedBall
  refine ⟨b,hc,hk.of_isClosed_subset (isClosed_tsupport b) ht,ht.trans hsub,
    fun y => (hb' (mem_range_self y)).1,fun x => ?_⟩
  obtain ⟨a,ha,y,hy,h⟩ := mem_iUnion₂.mp (hS (mem_univ x))
  have hh : y ∈ support b := hb.symm ▸ mem_iUnion₂.mpr ⟨a,ha,hy⟩
  exact ⟨y,hs a hy,h,lt_of_le_of_ne (hb' (mem_range_self y)).1 (Ne.symm hh)⟩

variable (h : Action D δ) {b : ℂ → ℝ} (hk : HasCompactSupport b) (hd : tsupport b ⊆ D)

include h hk hd in
theorem Action.finite_near {z : ℂ} (hz : z ∈ D) :
    ∃ S : Finset G, ∀ᶠ y in 𝓝 z, ∀ g : G, δ g y ∈ tsupport b → g ∈ S := by
  classical
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.openSet.mem_nhds hz)
  have hf := h.proper _ _ (isCompact_closedBall z r) hB hk hd
  refine ⟨hf.toFinset,?_⟩
  filter_upwards [closedBall_mem_nhds z hr] with y hy g hg
  exact hf.mem_toFinset.mpr ⟨δ g y,mem_image_of_mem _ hy,hg⟩

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
