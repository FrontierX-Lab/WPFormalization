import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesSystem

/-! Count every marked end once, using its unique centered disk. -/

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

variable (β : Fin S.size → Ω)
    (hs : ∀ i z, z ∈ ball (0 : ℂ) (S.disk i).small.r →
      (∀ t, (S.disk i).point z ≠ C.prestable.marks t) → ContDiffAt ℝ ∞ (β i) z)

local notation "T" i:max j:max => Plane.Cover.change (System.cover S) i j

variable (hi : ∀ i, Integrable (fun z => S.weight i i z * curl (β i) z))
    (r : Fin n → ℝ)
    (hp : ∀ i t, (S.disk i).point 0 = C.prestable.marks t →
      ∃ ε > 0, Tendsto (fun m : ℕ => ∫ z in ball (0 : ℂ) ε,
        exterior (annulus (m + 1)) (β i) z) atTop (𝓝 (r t)))

open scoped Classical in
def boundaryTerm (i : Fin S.size) (t : Fin n) : ℝ :=
  if (S.disk i).point 0 = C.prestable.marks t then r t else 0

theorem boundary_sum :
    (∑ i, ∑ t, boundaryTerm S r i t) = ∑ t, r t := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨i, he, hu⟩ := S.centre t
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left he
  · intro j _ hj
    exact ite_eq_right (fun h => hj (hu j 0 (mem_closedBall_self (S.disk j).pos.le) h).1)
  simp

include hs hi hp in
theorem patch (i : Fin S.size) :
    (∫ z, S.weight i i z * curl (β i) z) =
      -((∫ z, exterior (S.weight i i) (β i) z) + ∑ t, boundaryTerm S r i t) := by
  classical
  have hw : Test (S.weight i i) := ⟨S.weight_smooth i i, S.weight_compact i⟩
  have h₀ (z : ℂ) (hz : z ∈ tsupport (S.weight i i))
      (t : Fin n) (ht : (S.disk i).point z = C.prestable.marks t) : z = 0 :=
    (S.patch i).isolated z
      (ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le (S.weight_inner i hz))) t ht
  by_cases hm : ∃ t, (S.disk i).point 0 = C.prestable.marks t
  · obtain ⟨t, ht⟩ := hm
    have he : (∑ a, boundaryTerm S r i a) = r t := by
      rw [Finset.sum_eq_single t]
      · exact ite_eq_left ht
      · intro a _ ha
        exact ite_eq_right (fun h => ha (Orders.marks_injective (C := C) (h.symm.trans ht)))
      simp
    obtain ⟨ε, hε, hc⟩ := hp i t ht
    rw [he]
    apply punctured hw (S.weight_one i ht) _ (hi i) hε hc
    intro z hz hn
    apply hs i z (S.weight_inner i hz)
    exact fun a h => hn (h₀ z hz a h)
  have he : (∑ t, boundaryTerm S r i t) = 0 :=
    Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hm ⟨t, h⟩)
  rw [he, add_zero]
  apply compact hw _ (hi i)
  intro z hz
  apply hs i z (S.weight_inner i hz)
  intro t h
  apply hm
  exact ⟨t, (h₀ z hz t h) ▸ h⟩

include hs hi hp in
theorem stokes
    (he : ∀ i j z, z ∈ (T i j).source → (∀ t, (S.disk i).point z ≠ C.prestable.marks t) →
      β i z = (β j ((T i j) z)).comp (fderiv ℝ (T i j) z)) :
    (∑ i, ∫ z, S.weight i i z * curl (β i) z) = -∑ t, r t := by
  simp_rw [patch S β hs hi r hp]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, system_cancel S β hs he,
    boundary_sum, zero_add]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
