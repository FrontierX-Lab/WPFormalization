import Papers.WP.Proof.AlgebraicGeometry.ActualPencilArtinLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePencilAffineFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPrestableFamily

/-! Every stable marked curve over a local Artin ring with complex residue
field carries a framed pencil. The number of weight-two generators equals the
original genus and all generators reduce to the chosen ones on the special fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)

theorem weight_zero_unique (m r : ℕ) (j : Primitive m r) (h : weight m r j = 0) :
    j = none := by
  rcases j with _ | (_ | _) <;> simp [weight] at *

theorem exists_stable_artin_frame (hr : 2 < 2 * g + n)
    (ρ : A →+* ℂ) (hρ : Function.Surjective ρ) :
    let y := Spec.map (CommRingCat.ofHom ρ)
    let G := cartesianStableFamily F y
    ∃ (m : ℕ) (P : Coordinates G.prestable.curve)
      (B : AffineFrame G.prestable.projection P (weight m g) none)
      (T : Coordinates F.prestable.curve)
      (E : AffineFrame F.prestable.projection T (weight m g) none),
      Difference P.g P.V 1 ∧ Reduces (pullback.fst F.prestable.projection y) B E ∧
        Difference T.g T.V 1 := by
  let y := Spec.map (CommRingCat.ofHom ρ)
  let G := cartesianStableFamily F y
  let _ : IsProper F.prestable.projection := F.prestable.proper
  let _ : Flat F.prestable.projection := F.prestable.flat
  obtain ⟨P, m, r, hD, ⟨B⟩⟩ := exists_stablePencilAffineFrame G hr
  have he : r = g := B.genus.symm.trans (F.prestable.geometricFibres ℂ y).genus
  subst r
  obtain ⟨T, E, hE, hT⟩ := lift_artin ρ hρ (IsPullback.of_hasPullback F.prestable.projection y)
    (d := weight m g) (o := none) rfl (weight_zero_unique m g) B hD
  exact ⟨m, P, B, T, E, hD, hE, hT⟩

/-- Over every split complex local Artin ring, a stable curve has a framed
pencil on the original curve itself, with the prescribed genus. -/
theorem exists_stable_artin_pencil (hr : 2 < 2 * g + n)
    (σ : ℂ →+* A) (ρ : A →+* ℂ) (hρ : ρ.comp σ = RingHom.id ℂ) :
    ∃ (m : ℕ) (T : Coordinates F.prestable.curve),
      Difference T.g T.V 1 ∧
        Nonempty (AffineFrame F.prestable.projection T (weight m g) none) := by
  have hs : Function.Surjective ρ := fun z => ⟨σ z, DFunLike.congr_fun hρ z⟩
  obtain ⟨m, _, _, T, E, _, _, hT⟩ := exists_stable_artin_frame F hr ρ hs
  exact ⟨m, T, hT, ⟨E⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
