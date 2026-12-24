import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCoupledDisk

/-! Conformal transition through an arbitrary real twist. -/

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

theorem coupled_model {r : ℝ} {W V : ℍ → ℍ} (hd : CoupledDisk h B e f r σ W V) :
    ∃ G : ℍ → Surface h C',
      (∀ z ∈ readSet r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ G z ∧
        G z = forgetPoint h L (oldChart h₁ v (V z)) ∧ ∀ i, G z ≠ marked h i) ∧
      ∀ z ∈ readSet r, ∀ w ∈ readSet r, oldChart h f z = oldChart h f w → G z = G w := by
  let G := forgetPoint h L ∘ oldChart h₁ v ∘ V
  refine ⟨G,fun z hz => ⟨(forget_holomorphic h L _).comp z
    ((oldChart_smooth h₁ v _).comp z (hd.1 z hz).2.1),rfl,fun i hi => ?_⟩,
    fun z hz w hw he => ?_⟩
  · have hm : forgetPoint h L (marked h₁ i.succ) = marked h i := Surface.ext (L.marks i)
    have hk := congrArg (restorePoint h L) (hi.trans hm.symm)
    simp only [G,Function.comp_apply,restore_forget] at hk
    exact oldChart_regular h₁ v _ _ hk
  have ht : oldChart h₁ e (W z) = oldChart h₁ e (W w) := by
    rw [(hd.1 z hz).2.2,(hd.1 w hw).2.2,he]
  obtain ⟨d,hD⟩ := oldChart_word e ht
  have ha := hd.2 z hz w hw d hD
  exact congrArg (forgetPoint h L)
    ((oldChart_deck h₁ v d (V z)).symm.trans (congrArg (oldChart h₁ v) ha))

theorem transfer_disk (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n) {K : Set ℍ} (hK : IsCompact K) :
    ∃ r ∈ Ioo (0:ℝ) 1, K ⊆ readSet r ∧ ∃ U ∈ 𝓝 (marked (C := C) h t), ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : Lift h C) [Smooth M.source.prestable.projection],
      omittedMark h M ∈ U → ∀ (s : Raw) (e' : UniformizedBy h₁ M.source s),
      pairMoment 0 t.succ (toModuli s) < ε →
      ∀ (a : ℝ) (σ' : Raw), toMarkedClass σ' = pairTurn h₁ 0 t.succ a (toMarkedClass s) →
      ∀ (Y : StableMarkedCurveFamily k₀ g n) [Smooth Y.prestable.projection]
        (N : Lift h Y) [Smooth N.source.prestable.projection], ∀ v' : UniformizedBy h₁ N.source σ',
      ∃ (W V : ℍ → ℍ) (G : ℍ → Surface h Y), CoupledDisk h M e' f r σ' W V ∧
        (∀ z ∈ readSet r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ G z ∧
          G z = forgetPoint h N (oldChart h₁ v' (V z)) ∧ ∀ i, G z ≠ marked h i) ∧
        ∀ z ∈ readSet r, ∀ w ∈ readSet r, oldChart h f z = oldChart h f w → G z = G w := by
  obtain ⟨r,hr,hk,U,hu,ε,hε,hw⟩ := coupled_disk h f hs t hK
  refine ⟨r,hr,hk,U,hu,ε,hε,fun M _ hM s e' he a σ' hσ' Y _ N _ v' => ?_⟩
  obtain ⟨W,V,hd⟩ := hw M hM s e' he a σ' hσ'
  obtain ⟨G,hG,hG'⟩ := coupled_model h M e' f N v' hd
  exact ⟨W,V,G,hd,hG,hG'⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
