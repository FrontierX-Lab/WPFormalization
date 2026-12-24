import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedFibres

/-! Switching coefficient charts with explicit control of the two radii. -/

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

theorem model_norm (x : Model 1) : ‖x‖ = ‖x 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm x 0)
  intro j
  rw [Subsingleton.elim j (0 : Fin 1)]

theorem relabel_point (i : Index normalized) (x : Model 1) :
    Nonempty ((fullPieces f).curve i x ⟶ (fullPieces f).curve (label i.1) x) :=
  ⟨(homEquiv f i (label i.1) x x).symm ⟨1, by simp [label]⟩⟩

private theorem choose_unit (z : ℂ) (hz : z ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ u : ℂˣ, (u : ℂ) ^ m * z = 1 := by
  obtain ⟨w, he⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ hm
  have hw : w ≠ 0 := fun h => inv_ne_zero hz (he.symm.trans (by rw [h, zero_pow hm.ne']))
  exact ⟨Units.mk0 w hw, by change w ^ m * z = 1; rw [he, inv_mul_cancel₀ hz]⟩

theorem cross_norm (x y : Model 1) (a : (fullPieces f).curve (label true) x ⟶
    (fullPieces f).curve (label false) y) : ‖x‖ ^ 2 * ‖y‖ ^ 3 = 1 := by
  obtain ⟨u,h₁,h₂⟩ := homEquiv f (label true) (label false) x y a
  change (u : ℂ) ^ 4 * 1 = y 0 at h₁
  change (u : ℂ) ^ 6 * x 0 = 1 at h₂
  rw [model_norm, model_norm, ← h₁, mul_one, norm_pow]
  have e := congrArg norm h₂
  rw [norm_mul, norm_pow, norm_one] at e
  calc
    _ = (‖(u : ℂ)‖ ^ 6 * ‖x 0‖) ^ 2 := by ring
    _ = 1 := by rw [e, one_pow]

theorem cross_left (x : Model 1) (hx : 0 < ‖x‖) :
    ∃ y, Nonempty ((fullPieces f).curve (label true) x ⟶ (fullPieces f).curve (label false) y) := by
  rw [model_norm, norm_pos_iff] at hx
  obtain ⟨u, hu⟩ := choose_unit _ hx 6 (by decide)
  let y : Model 1 := fun _ => (u : ℂ) ^ 4
  exact ⟨y, ⟨(homEquiv f _ _ _ _).symm ⟨u, mul_one _, hu⟩⟩⟩

theorem cross_right (y : Model 1) (hy : 0 < ‖y‖) :
    ∃ x, Nonempty ((fullPieces f).curve (label false) y ⟶ (fullPieces f).curve (label true) x) := by
  rw [model_norm, norm_pos_iff] at hy
  obtain ⟨u, hu⟩ := choose_unit _ hy 4 (by decide)
  let x : Model 1 := fun _ => (u : ℂ) ^ 6
  exact ⟨x, ⟨(homEquiv f _ _ _ _).symm ⟨u, hu, mul_one _⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
