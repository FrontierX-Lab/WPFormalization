import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSeam

/-! Global free basis and oriented peripheral boundaries on either side of a cuff. -/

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

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open FreeGroup (of)

theorem free_triple (x y z : Word)
    (h : ∀ (K : Type) [Group K] (a b c : K),
      ∃! f : Word →* K, f x = a ∧ f y = b ∧ f z = c) :
    Nonempty (FreeGroup (Fin 3) ≃* Word) := by
  let f : FreeGroup (Fin 3) →* Word := FreeGroup.lift ![x, y, z]
  have h₀ : f (of 0) = x := by simp [f]
  have h₁ : f (of 1) = y := by simp [f]
  have h₂ : f (of 2) = z := by simp [f]
  obtain ⟨k, hx, hy, hz⟩ := (h (FreeGroup (Fin 3)) (of 0) (of 1) (of 2)).exists
  have hl : k.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · exact (congrArg k h₀).trans hx
    · exact (congrArg k h₁).trans hy
    exact (congrArg k h₂).trans hz
  have hr : f.comp k = MonoidHom.id _ :=
    (h _ x y z).unique
      ⟨(congrArg f hx).trans h₀, (congrArg f hy).trans h₁, (congrArg f hz).trans h₂⟩
      ⟨rfl, rfl, rfl⟩
  exact ⟨MulEquiv.ofBijective f ⟨(show Function.LeftInverse k f from
    fun u => DFunLike.congr_fun hl u).injective, (show Function.RightInverse k f from
    fun u => DFunLike.congr_fun hr u).surjective⟩⟩

theorem peripheral_inverse {x : Word} (h : Peripheral P x) : Peripheral P x⁻¹ := by
  obtain ⟨i, d, hd | hd⟩ := h
  · exact ⟨i, d, Or.inr (by rw [hd]; group)⟩
  exact ⟨i, d, Or.inl (by rw [hd]; group)⟩

def cuffBoundary (P : PeripheralSystem G.val n) (H : Subgroup Word) (a : Word) :=
  ∃ x y : Word, x ∈ H ∧ y ∈ H ∧ Peripheral P x ∧ Peripheral P y ∧ x * y = a

theorem reverse_boundary {H : Subgroup Word} {a : Word} (h : cuffBoundary P H a) :
    cuffBoundary P H a⁻¹ := by
  obtain ⟨x, y, hx, hy, hp, hq, rfl⟩ := h
  exact ⟨y⁻¹, x⁻¹, H.inv_mem hy, H.inv_mem hx, peripheral_inverse hq, peripheral_inverse hp,
    (mul_inv_rev x y).symm⟩

theorem trinion_boundary {H : Subgroup Word} {a : Word} (B : FreeGroup Bool ≃* H)
    (hb : (B (of false)).val = a ∨ (B (of false)).val = a⁻¹)
    (hp : Peripheral P (B (of true)).val) (hq : Peripheral P (B (of false * of true)).val) :
    cuffBoundary P H a := by
  have he : cuffBoundary P H (B (of false)).val := by
    refine ⟨_, _, (B (of false * of true)).property, H.inv_mem (B (of true)).property, hq,
      peripheral_inverse hp, ?_⟩
    rw [map_mul, Subgroup.coe_mul, mul_inv_cancel_right]
  rcases hb with h | h
  · rwa [h] at he
  rw [h] at he
  simpa only [inv_inv] using reverse_boundary he

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
