import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFiniteCentres

/-! Near each prescribed rational point the unique centred disk carries the
full partition weight. No other closed disk in the system meets that point. -/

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

variable {M : Set (Point C.prestable.curve)} {S : System F C}

theorem Isolates.centre (h : S.Isolates M) {x : Point C.prestable.curve} (hx : x ∈ M)
    (hp : x ≫ C.prestable.projection = 𝟙 _) :
    ∃ i, (S.disk i).point 0 = x ∧ ∀ j z, z ∈ closedBall (0 : ℂ) (S.disk j).r →
      (S.disk j).point z = x → j = i ∧ z = 0 := by
  obtain ⟨i,z,hz,he⟩ := S.covers ⟨x,hp⟩
  have hr : (S.disk i).r / 4 ≤ (S.disk i).r :=
    div_le_self (S.disk i).pos.le (by norm_num)
  have h₀ := h i z (ball_subset_closedBall (ball_subset_ball hr hz)) (he.symm ▸ hx)
  subst z
  refine ⟨i,he,?_⟩
  intro j z hz he'
  have h₀ := h j z hz (he'.symm ▸ hx)
  subst z
  exact ⟨S.distinct (he'.trans he.symm), rfl⟩

theorem Isolates.weight (hu : S.Isolates M) {i : Fin S.size} (h : (S.disk i).point 0 ∈ M) :
    S.weight i i =ᶠ[𝓝 (0 : ℂ)] 1 := by
  let _ := C.prestable.proper
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, j ≠ i → S.weight i j z = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hx : ∀ y ∈ closedBall (0 : ℂ) (S.disk j).bump.rOut,
        (S.disk i).point 0 ≠ (S.disk j).point y := by
      intro y hy he
      have hz := ball_subset_closedBall (ball_subset_ball (S.disk j).small_lt.le
        ((S.disk j).half_small hy))
      have h₀ := hu j y hz (he ▸ h)
      subst y
      exact hj (S.distinct he.symm)
    filter_upwards [(S.disk i).cutoff_avoid (S.disk j) (mem_ball_self (S.disk i).pos) hx]
      with z hz _
    rw [System.weight,show (S.disk j).cutoff ((S.disk i).point z) = 0 from hz,zero_div,mul_zero]
  filter_upwards [ht,ball_mem_nhds (0 : ℂ) (S.disk i).small.pos] with z hz hz'
  have hl := ball_subset_ball (S.disk i).small_lt.le hz'
  have hp := S.total_pos ((S.disk i).ground_eq (ball_subset_closedBall hl))
  have hu : ∑ j, S.weight i j z = 1 := by
    simp only [S.weight_at i _ hz',← Finset.sum_div]
    exact div_self hp.ne'
  rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)] at hu
  exact hu


end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
