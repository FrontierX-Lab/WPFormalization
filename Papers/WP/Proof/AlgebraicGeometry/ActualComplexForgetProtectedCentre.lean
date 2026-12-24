import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetChosenDisks

/-! The local partition has weight one at any protected centre. -/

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

variable (S : System F C) (i j : Fin S.size)


def alone : Prop := ∀ j, i ≠ j → ∀ t ∈ closedBall (0 : ℂ) (S.disk j).r,
  (S.disk i).point 0 ≠ (S.disk j).point t

variable {α : Type} (p : α → Point C.prestable.curve)

theorem isolated (hs : ∀ j, (S.patch j).protects p)
    (h : ∃ a, (S.disk i).point 0 = p a) : S.alone i := by
  obtain ⟨a,ha⟩ := h
  intro j hn t ht he
  have hh := hs j t ht a (he.symm.trans ha)
  subst t
  exact hn (S.distinct he)

theorem designated (hs : ∀ j, (S.patch j).protects p) (a : α)
    (ha : p a ≫ C.prestable.projection = 𝟙 _) :
    ∃ i, (S.disk i).point 0 = p a := by
  obtain ⟨i,z,hz,he⟩ := S.covers ⟨p a,ha⟩
  have hr : (S.patch i).disk.r / 4 ≤ (S.patch i).disk.r :=
    div_le_self (S.patch i).disk.pos.le (by norm_num)
  have h := hs i _ (ball_subset_closedBall (ball_subset_ball hr hz)) a he
  subst z
  exact ⟨i,he⟩

theorem plateau (ha : S.alone i) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ ≤ r →
      S.weight i i z = 1 ∧ ∀ j, i ≠ j → ∀ t ∈ closedBall (0 : ℂ) (S.disk j).r,
        (S.disk i).point z ≠ (S.disk j).point t := by
  let _ := C.prestable.proper
  have hav : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, i ≠ j → ∀ t ∈ closedBall (0 : ℂ) (S.disk j).r,
        (S.disk i).point z ≠ (S.disk j).point t := by
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact ((S.disk i).avoid (S.disk j) (mem_closedBall_self (S.disk i).pos.le)
      (isCompact_closedBall _ _) Set.Subset.rfl (ha j h)).mono fun _ hh _ => hh
  obtain ⟨r,hp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hav.and (ball_mem_nhds (0 : ℂ) (S.disk i).small.pos))
  refine ⟨r,hp,fun z hz => ?_⟩
  obtain ⟨h,hz'⟩ := hr (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
  refine ⟨?_,h⟩
  have hl := ball_subset_ball (S.disk i).small_lt.le hz'
  have ht := S.total_pos ((S.disk i).ground_eq (ball_subset_closedBall hl))
  have hu : ∑ j, S.weight i j z = 1 := by
    simp only [S.weight_at i _ hz',← Finset.sum_div]
    exact div_self ht.ne'
  rw [Finset.sum_eq_single i _ (by simp)] at hu
  · exact hu
  intro j _ hn
  rw [S.weight_at _ _ hz']
  have hc : (S.disk j).cutoff ((S.disk i).point z) = 0 := by
    by_contra hh
    obtain ⟨t,ht,he⟩ := (S.disk j).cutoff_support hh
    exact h j (Ne.symm hn) t (ball_subset_closedBall
      (ball_subset_ball (S.disk j).small_lt.le ((S.disk j).half_small ht))) he.symm
  rw [hc,zero_div]

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
