import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStack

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
theorem waistStack_near (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (k : X₁ → (Q).Orbits) (hk : Reflected hr τ k)
    (w : (Q).Orbits) (N : ℕ) (W : Set (Q).Orbits) (hW : W ∈ 𝓝 w) :
    ∃ A ∈ 𝓝 w, ∃ δ : ℝ, 0 < δ ∧ ∀ m, k m ∈ A →
      ∀ (D : ReferencePants (R₁) (P₁) g) (F : ClassicalFNCoordinates D 0)
        (S : List I₁), S.length ≤ N → (∀ j ∈ S, cuff D j m < δ) →
        ∀ u, k (waistStack hr F S u m) ∈ W := by
  obtain ⟨⟨i, x, hx⟩, rfl⟩ := (Q).orbit_surjective w
  induction N generalizing W with
  | zero =>
    refine ⟨W, hW, 1, one_pos, ?_⟩
    intro m hm D F S hS _ _
    have he' : S = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hS)
    subst S
    exact hm
  | succ N ih =>
    obtain ⟨δ, hδ, hd⟩ := waist_near_nodes hr i hx W hW s T hT ht he τ hτ
    obtain ⟨U, hU, ho, hu⟩ := _root_.mem_nhds_iff.mp hd
    have hn := (orbitPatch_open hr i ho).mem_nhds
      (show (Q).orbit ⟨i, x, hx⟩ ∈ orbitPatch hr i U from ⟨x, hu, hx, rfl⟩)
    obtain ⟨A, hA, η, hη, ha⟩ := ih _ hn
    refine ⟨_, inter_mem hA hW, min δ η, lt_min hδ hη, ?_⟩
    intro m hm D F S hS hs u
    cases S with
    | nil => exact hm.2
    | cons j S =>
      let m' := waistStack hr F S u m
      obtain ⟨y, hy, hiy, hym⟩ := ha m hm.1 D F S (Nat.le_of_succ_le_succ hS)
        (fun l hl => (hs l (List.mem_cons_of_mem _ hl)).trans_le (min_le_right _ _)) u
      obtain ⟨r, hr', h₂⟩ := hk.2.1 m'
      obtain ⟨hs', he'⟩ := rawPoint_lift hr i hiy (h₂.symm.trans hym.symm)
      obtain ⟨v, hv, hv'⟩ := hk.2.1 (waistTurn F j (u j) m')
      obtain ⟨hs'', he''⟩ := (raw_orbit hr v).choose_spec
      let z := (raw_orbit hr v).choose
      change k (waistTurn F j (u j) m') ∈ W
      rw [hv']
      apply hU hy hiy hs' r he' D F j _ (u j) z.1 z.2.val z.2.property hs'' v he''
      · rw [hr']
        exact congrArg (forgetMarking (P₁) 0) hv
      rw [hr']
      unfold m'
      rw [waistStack_cuff]
      exact (hs j (List.mem_cons_self)).trans_le (min_le_left _ _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
