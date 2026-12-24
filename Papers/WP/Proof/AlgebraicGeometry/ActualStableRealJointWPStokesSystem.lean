import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCenter
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedOrders

/-! Near each isolated mark all partition weights are locally constant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open StableMarkedFamilyOver Clutch.Contract

local notation "𝕜" => Spec (CommRingCat.of ℂ)
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily 𝕜 g n}
    (S : System F C)

theorem weight_constant (i j : Fin S.size) {t : Fin n}
    (h : (S.disk i).point 0 = C.prestable.marks t) :
    ∃ c, S.weight i j =ᶠ[𝓝 (0 : ℂ)] fun _ => c := by
  by_cases hj : j = i
  · subst j
    exact ⟨1, S.weight_one i h⟩
  obtain ⟨a, _, he⟩ := S.centre t
  have hi := (he i 0 (mem_closedBall_self (S.disk i).pos.le) h).1
  refine ⟨0, notMem_tsupport_iff_eventuallyEq.mp ?_⟩
  intro hu
  obtain ⟨_, w, hw, hx⟩ := S.weight_in i j (mem_ball_self (S.disk i).small.pos) hu
  have hw' := ball_subset_closedBall (ball_subset_ball (S.disk j).small_lt.le hw)
  exact hj ((he j w hw' (hx.symm.trans h)).1.trans hi.symm)

variable (β : Fin S.size → Ω)
    (hs : ∀ i z, z ∈ ball (0 : ℂ) (S.disk i).small.r →
      (∀ t, (S.disk i).point z ≠ C.prestable.marks t) → ContDiffAt ℝ ∞ (β i) z)

local notation "T" i:max j:max => Plane.Cover.change (System.cover S) i j

include hs in
theorem system_cancel
    (he : ∀ i j z, z ∈ (T i j).source → (∀ t, (S.disk i).point z ≠ C.prestable.marks t) →
      β i z = (β j ((T i j) z)).comp (fderiv ℝ (T i j) z)) :
    (∑ i, ∫ z, exterior (S.weight i i) (β i) z) = 0 := by
  refine cancel S.cover β ?_ ?_
  · intro i j z hz
    have h := S.weight_inner i hz
    by_cases hv : ∀ t, (S.disk i).point z ≠ C.prestable.marks t
    · exact Or.inl (hs i z h hv)
    push Not at hv
    obtain ⟨t, ht⟩ := hv
    have he' := ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le h)
    have hz' := (S.patch i).isolated z he' t ht
    subst z
    exact Or.inr (weight_constant S i j ht)
  intro i j
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with z hz hu
  apply he i j z hu
  intro t h
  exact hz ((S.patch i).isolated z
    (ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hu.1)) t h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
