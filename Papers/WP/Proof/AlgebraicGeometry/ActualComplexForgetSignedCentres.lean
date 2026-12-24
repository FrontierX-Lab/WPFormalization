import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProtectedCentre

/-! Signed sums at prescribed points, allowing weights at coincident points. -/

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


variable {α : Type} [Fintype α] (p : α → Point C.prestable.curve) (m : α → ℤ)

open scoped Classical in
def mass (x : Point C.prestable.curve) : ℤ := ∑ a, if x = p a then m a else 0

theorem mass_support (x : Point C.prestable.curve) (h : mass p m x ≠ 0) :
    ∃ a, x = p a := by
  classical
  by_contra! hn
  exact h (Finset.sum_eq_zero fun a _ => ite_eq_right (hn a))

theorem sum_mass (hs : ∀ j, (S.patch j).protects p)
    (hg : ∀ a, p a ≫ C.prestable.projection = 𝟙 _) :
    (∑ j, mass p m ((S.disk j).point 0)) = ∑ a, m a := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨u,hk⟩ := S.designated p hs a (hg a)
  rw [Finset.sum_eq_single u,ite_eq_left hk]
  · intro l _ hn
    exact ite_eq_right fun he => hn (S.distinct (he.trans hk.symm))
  simp

theorem radii (hs : ∀ j, (S.patch j).protects p) :
    ∃ r : Fin S.size → ℝ, (∀ i, 0 < r i) ∧
      (∀ i, mass p m ((S.disk i).point 0) ≠ 0 → ∀ z : ℂ, ‖z‖ ≤ r i → S.weight i i z = 1) ∧
      ∀ i j z, i ≠ j → z ∈ (S.cover.change i j).source →
        (mass p m ((S.disk i).point 0) ≠ 0 → r i < ‖z‖) ∧
        (mass p m ((S.disk j).point 0) ≠ 0 → r j < ‖S.cover.change i j z‖) := by
  classical
  have ha : ∀ u, ∃ a : ℝ, 0 < a ∧ (mass p m ((S.disk u).point 0) ≠ 0 →
      ∀ z : ℂ, ‖z‖ ≤ a →
        S.weight u u z = 1 ∧ ∀ j, u ≠ j → ∀ t ∈ closedBall (0 : ℂ) (S.disk j).r,
          (S.disk u).point z ≠ (S.disk j).point t) := by
    intro u
    by_cases hk : mass p m ((S.disk u).point 0) = 0
    · exact ⟨1,one_pos,fun h => (h hk).elim⟩
    obtain ⟨a,hp,h⟩ := S.plateau u (S.isolated u p hs (mass_support p m _ hk))
    exact ⟨a,hp,fun _ => h⟩
  choose r hr hh using ha
  refine ⟨r,hr,fun u h z hz => (hh u h z hz).1,?_⟩
  intro u l z hn hz
  obtain ⟨hx,hy,he⟩ := S.changes u l hz
  exact ⟨fun h => lt_of_not_ge fun hl =>
    (hh u h z hl).2 l hn _ (ball_subset_closedBall hy) he,
    fun h => lt_of_not_ge fun hl =>
    (hh l h _ hl).2 u (Ne.symm hn) z (ball_subset_closedBall hx) he.symm⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
