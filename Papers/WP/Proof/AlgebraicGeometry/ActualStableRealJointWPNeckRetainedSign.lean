import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBidirectional

/-! Forgetting a different puncture keeps the positive generator, including its direction. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "β" => Deck (Subtype.val R₁)

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "C₁" => Lift.source B

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

open Physical Physical.Surgery
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "X₀" => BorderedWP.MarkedClass P₁ 0


variable {C' : StableMarkedCurveFamily k₀ g n} [Smooth C'.prestable.projection]
    (L : Lift h C') [Smooth L.source.prestable.projection]
    {σ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    (v : UniformizedBy (stable_succ h) L.source σ)


variable {υ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (u : UniformizedBy h C' υ)

variable (J : Surface h C ≃ₜ Surface h C') (R S : ℍ ≃ₜ ℍ)
    (he : ∀ z, J (forgetPoint h B (oldChart (stable_succ h) e z)) =
      forgetPoint h L (oldChart (stable_succ h) v (R z)))
    (hs : ∀ z, oldChart h u (S z) = J (oldChart h f z))

theorem retained_generator (H : ℍ → ℍ) (hc : Continuous H)
    (hp : ∀ z, oldChart h f (H z) = forgetPoint h B (oldChart h₁ e z)) (i : Fin n) :
    ∃ d : γ, ∀ z, H (ρ.val.hom ((P₁).generator i.succ) • z) =
      τ.val.hom (d * (P₀).generator i * d⁻¹) • H z := by
  have hs := Deletion.period h B e f H hc (fun z => congrArg Surface.point (hp z))
    i.succ (word τ i).val (by
      intro E hE
      obtain ⟨v, r, hv⟩ := Deletion.end_lift h f E i (hE.trans (B.marks i))
      refine ⟨v, r, fun z hz => ⟨(hv z hz).1, (hv z hz).2.1, ?_⟩⟩
      rw [(hv z hz).2.2, ← word_deck]
      rfl)
  obtain ⟨c, hc'⟩ := hs
  obtain ⟨d, rfl⟩ := (lift τ).surjective c
  refine ⟨d, fun z => ?_⟩
  rw [hc', ← lift_smul τ, map_mul, map_mul, map_inv]
  rfl

include he hs in
theorem retained_anchor :
    ∃ (H G : ℍ → ℍ), Continuous H ∧ Continuous G ∧
      (∀ z, oldChart h f (H z) = forgetPoint h B (oldChart h₁ e z)) ∧
      (∀ z, oldChart h u (G z) = forgetPoint h L (oldChart h₁ v z)) ∧
      ∀ z, S (H z) = G (R z) := by
  obtain ⟨H, hH, hh⟩ := forget_lift h B e f
  obtain ⟨A, hA, ha⟩ := forget_lift h L v u
  have hp (z : ℍ) : oldChart h f (H z) = forgetPoint h B (oldChart h₁ e z) :=
    Surface.ext (hh z)
  have hq (z : ℍ) : oldChart h u (A z) = forgetPoint h L (oldChart h₁ v z) :=
    Surface.ext (ha z)
  have hi (z : ℍ) : oldChart h u (A (R z)) = oldChart h u (S (H z)) := by
    rw [hq, hs, hp, he]
  obtain ⟨a, hbase⟩ := oldChart_word u (hi UpperHalfPlane.I)
  let G := fun z => (lift υ a : SL₂) • A z
  have hg : Continuous G := (isometry_smul ℍ (lift υ a : SL₂)).continuous.comp hA.continuous
  have hG (z : ℍ) : oldChart _ u (G z) = forgetPoint _ L (oldChart _ v z) := by
    simp only [G, lift_smul, oldChart_deck, hq]
  refine ⟨H, G, hH.continuous, hg, hp, hG, ?_⟩
  have hmain : S ∘ H = G ∘ R := by
    refine (OrbitSurface.projection_isCoveringMap (Δ υ)).eq_of_comp_eq
      (S.continuous.comp hH.continuous) (hg.comp R.continuous) ?_ UpperHalfPlane.I ?_
    · funext z
      apply (oldPoint_isOpenEmbedding (Δ υ)).injective
      apply u.choose.symm.injective
      change oldChart _ u (S (H z)) = oldChart _ u (G (R z))
      rw [hG, ← hq, hi]
    · simpa only [Function.comp_apply, G, lift_smul] using hbase.symm
  exact fun z => congrFun hmain z


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
