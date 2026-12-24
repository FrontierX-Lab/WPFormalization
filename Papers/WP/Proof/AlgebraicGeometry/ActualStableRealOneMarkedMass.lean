import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedSheets

/-! The regular chart mass and a uniform bound for the normalized weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open Pieces Filter
open scoped _root_.Topology ContDiff
variable (f : Frame)

local notation "j₄" => label true
local notation "j₆" => label false
variable (R : (fullPieces f).Pairs)

theorem first_mass {r : ℝ} (hr : 0 < r) (x : Model 1) (hx : ‖x‖ ≤ r) :
    mass R (bump f true r hr) j₄ x = 4 := by
  classical
  let u := bump f true r hr
  have hx' : x ∈ (fullPieces f j₄).coordinates.domain := Set.mem_univ _
  have hs : ∀ y : Model 1, ‖y‖ = ‖x‖ → y ∈ u.support :=
    fun y e => u.supported y ((bump_one f true hr (e.le.trans hx)).trans_ne one_ne_zero)
  let _ := finite_sheets u R hx'
  let _ := Fintype.ofFinite ((fullPieces f).Sheets j₄ u.target x u.support)
  change mass R u j₄ x = 4
  rw [mass_sheets R u hx', finsum_eq_sum_of_fintype]
  have he (a : (fullPieces f).Sheets j₄ u.target x u.support) : u.weight a.1.val = 1 := by
    have e := rootOf_spec f x (y := a.1.val) a.2
    apply bump_one f true hr
    rw [← e, rotate_norm]
    exact hx
  have hc : Nat.card ((fullPieces f).Sheets j₄ u.target x u.support) = 4 := sheet_count f x hs
  rw [Nat.card_eq_fintype_card] at hc
  simp only [he, Finset.sum_const, Finset.card_univ, hc]
  norm_num

theorem cross_mass_zero {s : ℝ} (hs : 0 < s) (x : Model 1)
    (hx : ‖x‖ ^ 2 * (2 * s) ^ 3 < 1) : mass R (bump f false s hs) j₄ x = 0 := by
  rw [mass_sheets R _ (show x ∈ (fullPieces f j₄).coordinates.domain from Set.mem_univ _)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  have h : ‖a.1.val‖ ≤ 2 * s := by
    have e : a.1.val ∈ Metric.closedBall (0 : Model 1) (2 * s) := a.1.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using e
  have e := cross_norm f x a.1.val a.2
  exact False.elim (hx.not_ge (e ▸
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 3) (sq_nonneg ‖x‖)))

theorem normalized_weight_le {N : ℕ} (U : FiniteCover (fullPieces f) N)
    (k : Fin N) (x : Model 1) : (U.normalized R k).weight x ≤ 1 := by
  classical
  let u := U.piece k
  have hx : x ∈ (fullPieces f u.target).coordinates.domain := Set.mem_univ _
  change u.weight x / U.total R u.target x ≤ 1
  rw [div_le_iff₀ (U.positive R hx), one_mul]
  by_cases h : u.weight x = 0
  · rw [h]
    exact (U.positive R hx).le
  have hn (a : Fin N) : 0 ≤ mass R (U.piece a) u.target x := by
    rw [mass_sheets R _ hx]
    exact finsum_nonneg fun _ => (U.piece a).nonneg _
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => mass R (U.piece a) u.target x)
    (fun a _ => hn a) (Finset.mem_univ k))
  let _ := finite_sheets u R hx
  let _ := Fintype.ofFinite ((fullPieces f).Sheets u.target u.target x u.support)
  let z : (fullPieces f).Sheets u.target u.target x u.support := ⟨⟨x, u.supported x h⟩, 𝟙 _⟩
  change u.weight x ≤ mass R u u.target x
  rw [mass_sheets R _ hx, finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (f := fun a => u.weight a.1.val) (fun _ _ => u.nonneg _)
    (Finset.mem_univ z)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
