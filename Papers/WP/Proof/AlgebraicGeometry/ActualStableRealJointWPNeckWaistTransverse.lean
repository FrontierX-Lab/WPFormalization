import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistUniform

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ hr)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ hr)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ hr)).generator i)))
    (τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0)
    (hτ : ∀ w b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))

include he hτ in
theorem waist_transverse (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (hs : 2 < 2 * g + (n + 1 - 2))
    (k : X₁ → (Q).Orbits) (hk : Reflected hr τ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : ReferencePants (R₁) (P₁) g) (F : ClassicalFNCoordinates D 0)
      (i j : I₁), BasedWaist D i 0 t.succ → i ≠ j → ∀ m, cuff D j m < δ →
        AtlasZero hr t (fun a => k (waistTurn F j a m)) := by
  let L := turnRadius / 2
  have hL : 0 < L := half_pos turnRadius_pos
  let ε := L^2 / 2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, hδ, h⟩ := waist_uniform hr t k ε
    (waist_region hr t s he τ hτ T hT ht hs ε hε k hk)
  refine ⟨δ, hδ, ?_⟩
  intro D F i j hi hij m hm
  obtain ⟨f, hf, hf', b, hb⟩ := waist_scale hr F i j hij m
  let S := {u : Set.Ioi (0 : ℝ) | AtlasZero hr t (fun a => k (waistTurn F j a (f u)))}
  have hloc (u : Set.Ioi (0 : ℝ)) : ∀ᶠ v in 𝓝 u, v ∈ S ↔ u ∈ S :=
    waist_scale_local hr t hk F j h f hf (fun z => (hf' z).2.trans_lt hm) u
  have hsc : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      exact fun u hu => (hloc u).mono fun _ hv hv' => hu (hv.mp hv')
    rw [isOpen_iff_mem_nhds]
    exact fun u hu => (hloc u).mono fun _ hv => hv.mpr hu
  let d : Set.Ioi (0 : ℝ) := ⟨L, hL⟩
  have hd : d ∈ S := by
    obtain ⟨A, hA, W, _, ha⟩ := h (k (f d))
    apply (ha _ (mem_of_mem_nhds hA) D F j ((hf' d).2.trans_lt hm)).2
    have hl : cuff D i (f d) < turnRadius := (hf' d).1.trans_lt (half_lt_self turnRadius_pos)
    rw [(active_read h₁ hs F hi (f d) hl).1, (hf' d).1]
  let _ : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have he' : S = univ := hsc.eq_univ ⟨d, hd⟩
  rw [← hb]
  exact show b ∈ S by rw [he']; exact mem_univ b

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
