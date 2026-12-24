import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTracksShape
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyWeight

/-! A single radius about all moving roots retains full partition weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Plane
variable {a b : ℕ} {S : System F C} {A : Cut C 3 a} {B : Cut C 2 b}
    {L : Labels S A} {M : Labels S B}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {u v : Fin S.size → X × ℂ → ℂ} (J : Tracks L x u) (K : Tracks M x v)
    {m : Fin S.size → X × ℂ → ℝ}

local notation "R" i => Disk.r (Disk.small (S.disk i))

open Relative

omit [NormedSpace ℂ X] in
theorem full_radius {ι : Type} [Finite ι] (w : ι → X × ℂ → ℝ)
    (hw : ∀ i, w i =ᶠ[𝓝 (x, 0)] 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∀ i, ∀ z ∈ closedBall (0 : ℂ) T,
      restrict y (w i) =ᶠ[𝓝 z] 1 := by
  have h := (eventually_all.mpr hw).eventually_nhds
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,h⟩ := eventually_prod_iff.mp h
  obtain ⟨T,hT,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨T,hT,?_⟩
  filter_upwards [hU] with y hy i z hz
  have ht := ((continuous_const.prodMk continuous_id).tendsto z).eventually (h hy (hs hz))
  exact ht.mono fun _ he => he i

theorem Tracks.full_radius {a' b' : ℕ} {A' : Cut C a' b'} {L : Labels S A'}
    (J : Tracks L x u) (w : Fin S.size → X × ℂ → ℝ)
    (hw : ∀ j, w (L.index j) =ᶠ[𝓝 (x, 0)] 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∀ j, ∀ z ∈ closedBall (J.root j y) T,
      restrict y (w (L.index j)) =ᶠ[𝓝 z] 1 := by
  obtain ⟨T,hT,ht⟩ := System.full_radius (fun j => w (L.index j)) hw
  have h (j) : ∀ᶠ y in 𝓝 x, ‖J.root j y‖ < T / 2 := by
    have hn := (J.analytic j).continuousAt.norm.tendsto
    rw [J.origin j,norm_zero] at hn
    exact hn.eventually (gt_mem_nhds (half_pos hT))
  refine ⟨T / 2,half_pos hT,?_⟩
  filter_upwards [ht,eventually_all.mpr h] with y hy hh j z hz
  refine hy j z ?_
  rw [mem_closedBall,dist_zero_right]
  rw [mem_closedBall,dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z (J.root j y),hh j]

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
