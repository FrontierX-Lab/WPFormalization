import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWaistOrientation

/-! The two conjugate waist words freely generate the cut torus and have matching signs. -/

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
open WP.V5.Stage1.CoherentLift

def freePair {H : Type} [Group H] (u v : H) :=
  ∀ (K : Type) [Group K] (s t : K), ∃! f : H →* K, f u = s ∧ f v = t

theorem pair_basis {H : Type} [Group H] (B : FreeGroup Bool ≃* H) :
    freePair (B (of false)) (B (of false * of true)) := by
  intro K _ s t
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ : ∃! f : H →* K, f (B (of false)) = s ∧
      f (B (of true)) = s⁻¹ * t := by
    let r : FreeGroup Bool →* K := FreeGroup.lift fun i => if i then s⁻¹ * t else s
    let f := r.comp B.symm.toMonoidHom
    have hf (i : Bool) : f (B (of i)) = if i then s⁻¹ * t else s := by
      simp [f, r]
    refine ⟨f, ⟨hf false, hf true⟩, ?_⟩
    intro g h
    have he : g.comp B.toMonoidHom = f.comp B.toMonoidHom := by
      apply FreeGroup.ext_hom
      rintro (_ | _)
      · exact h.1.trans (hf false).symm
      exact h.2.trans (hf true).symm
    exact MonoidHom.ext fun x => by
      obtain ⟨v, rfl⟩ := B.surjective x
      exact DFunLike.congr_fun he v
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · rw [map_mul, map_mul, hf, hf', mul_inv_cancel_left]
  rintro q ⟨h, h'⟩
  rw [map_mul, map_mul, h] at h'
  exact hu q ⟨h, by rw [← h', inv_mul_cancel_left]⟩

theorem pair_inverse {H : Type} [Group H] {u v : H} (h : freePair u v) :
    freePair u⁻¹ v⁻¹ := by
  intro K _ s t
  obtain ⟨f, ⟨hs, ht⟩, hu⟩ := h K s⁻¹ t⁻¹
  refine ⟨f, ⟨by rw [map_inv, hs, inv_inv], by rw [map_inv, ht, inv_inv]⟩, ?_⟩
  rintro q ⟨h₁, h₂⟩
  exact hu q ⟨by rw [← h₁, map_inv, inv_inv], by rw [← h₂, map_inv, inv_inv]⟩

theorem pair_swap {H : Type} [Group H] {u v : H} (h : freePair u v) : freePair v u := by
  intro K _ s t
  obtain ⟨f, hf, hu⟩ := h K t s
  exact ⟨f, hf.symm, fun q hq => hu q hq.symm⟩

theorem pair_conjugate {H : Type} [Group H] {u v : H} (h : freePair u v) (d : H) :
    freePair (d⁻¹ * u * d) (d⁻¹ * v * d) := by
  intro K _ s t
  obtain ⟨f, hf, hu⟩ := h K s t
  let e := MulAut.conj d
  let r := f.comp e.toMonoidHom
  have he (x : H) : e (d⁻¹ * x * d) = x := by simp [e, mul_assoc]
  have he' (x : H) : r (d⁻¹ * x * d) = f x := congrArg f (he x)
  refine ⟨r, ⟨(he' u).trans hf.1, (he' v).trans hf.2⟩, ?_⟩
  intro q hq
  have hc : q.comp e.symm.toMonoidHom = f := by
    apply hu
    have hi (x : H) : e.symm x = d⁻¹ * x * d := e.symm_apply_eq.mpr (he x).symm
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi]
    exact hq
  exact MonoidHom.ext fun x => by
    have ha : q (e.symm (e x)) = f (e x) := DFunLike.congr_fun hc (e x)
    rw [e.symm_apply_apply] at ha
    exact ha

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
