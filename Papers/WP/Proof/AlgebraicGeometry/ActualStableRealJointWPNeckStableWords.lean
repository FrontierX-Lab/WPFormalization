import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBoundedCell
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.CofiniteFrickeCompactWords

/-! Bounded returns in a convergent family of pointed planes stabilize as literal words. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
local notation "o" => UpperHalfPlane.I

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

variable {I : Type} (l : Ultrafilter I) {u : I →
    BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hu : Tendsto u (l : Filter I) (𝓝 τ))
local notation "L" => (l : Filter I)

include hu in
theorem word_stable {z : I → ℍ} {x : ℍ} (hz : Tendsto z L (𝓝 x))
    (a : I → γ) {B : ℝ} (ha : ∀ᶠ j in L, dist (z j) ((u j).val.hom (a j) • z j) ≤ B) :
    ∃ b : γ, ∀ᶠ j in L, a j = b := by
  let D := dist x o + 1
  let K : Set PSL2 := (fun b : PSL2 => b • o) ⁻¹' closedBall o (D + B + D)
  have hk : IsCompact K := WP.V5.RootedHolonomy.isProperMap_psl_smul_I.isCompact_preimage
    (isCompact_closedBall _ _)
  obtain ⟨U, hU, he⟩ := actual_cofinite_fricke_locally_finite_compact_words τ
    (completeMarking τ).property.cofinite.2 K hk
  let A := {w : γ | ∃ σ ∈ U, σ.val.hom w ∈ K}
  have hh : ∀ᶠ j in L, a j ∈ A := by
    have hd : ∀ᶠ j in L, dist (z j) o < D :=
      (hz.dist tendsto_const_nhds).eventually (gt_mem_nhds (by dsimp [D]; linarith))
    filter_upwards [hu.eventually hU, hd, ha] with j hj hdj haj
    refine ⟨u j, hj, mem_closedBall.mpr ?_⟩
    let b := (u j).val.hom (a j)
    have hs : dist (b • o) (b • z j) = dist o (z j) := (isometry_smul ℍ b).dist_eq _ _
    change dist (b • o) o ≤ _
    refine (dist_triangle4 _ (b • z j) (z j) _).trans ?_
    rw [hs, dist_comm o, dist_comm _ (z j)]
    exact add_le_add (add_le_add hdj.le haj) hdj.le
  by_contra! hbad
  have nh : ∀ᶠ j in L, ∀ b ∈ A, a j ≠ b :=
    he.eventually_all.mpr (fun b _ => hbad b)
  obtain ⟨j, hj, hj'⟩ := (hh.and nh).exists
  exact hj' (a j) hj rfl

theorem automorphism_stable (ψ : I → γ ≃* γ)
    (hp : ∀ a : γ, ∃ b : γ, ∀ᶠ j in L, ψ j a = b) :
    ∃ p : γ ≃* γ, ∀ᶠ j in L, ψ j = p := by
  let : Group.FG γ := (Group.fg_iff_subgroup_fg _).mpr
    (finite_area_finitelyGenerated (actualWPReference g n h).val
      (actualWPReference g n h).property.2)
  obtain ⟨A, hs, hf⟩ := Group.fg_iff.mp (show Group.FG γ from inferInstance)
  choose b hb using hp
  have he : ∀ᶠ j in L, ∀ a ∈ A, ψ j a = b a := hf.eventually_all.mpr (fun a _ => hb a)
  obtain ⟨j, hj⟩ := he.exists
  refine ⟨ψ j, he.mono (fun k hk => ?_)⟩
  have hx : (ψ k).toMonoidHom = (ψ j).toMonoidHom :=
    MonoidHom.eq_of_eqOn_dense hs fun a ha => (hk a ha).trans (hj a ha).symm
  exact MulEquiv.ext (fun a => DFunLike.congr_fun hx a)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
