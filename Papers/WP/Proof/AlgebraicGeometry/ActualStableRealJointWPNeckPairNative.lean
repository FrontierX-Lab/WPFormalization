import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDeleteHom

/-! All products of peripheral words from distinct labels are primitive and interior. -/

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
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

theorem pair_native (i j : Fin (n + 1)) (hij : i ≠ j) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b) :
    InteriorWord (S₁) (b * a) ∧ ∀ d : β, ∀ k : ℕ, 2 ≤ k → d ^ k ≠ b * a := by
  obtain ⟨C,hC,B,hB⟩ := smooth_deletion h
  obtain ⟨ρ,e⟩ := uniformizes h₁ B.source
  constructor
  · obtain ⟨τ,f⟩ := uniformizes h C
    obtain ⟨H,hH,he⟩ := forget_lift h B e f
    have hh := Deletion.no_power h B e f H hH.continuous he i j hij a b ha hb
    constructor
    · exact fun h' => hh 0 1 0 (by simpa using h')
    rintro t ⟨u,hu|hu⟩
    · exact hh t u 1 (by simpa using hu)
    exact hh t u (-1) (by simpa using hu)
  let p := Equiv.swap i 0
  obtain ⟨r⟩ := nonempty_peripheralRelabelling (P₁) p
  have eq := @pslConjugateOrInverse_equivalence (actualWPReference g (n + 1) h₁).val
  have ht := eq.trans (r.peripheral i) (pslConjugateOrInverse_map r.deck ha)
  have hu := eq.trans (r.peripheral j) (pslConjugateOrInverse_map r.deck hb)
  have hi : p i = 0 := Equiv.swap_apply_left _ _
  have hj : p j ≠ 0 := hi ▸ p.injective.ne hij.symm
  obtain ⟨t,he⟩ := Fin.exists_succ_eq_of_ne_zero hj
  rw [hi] at ht
  rw [← he] at hu
  intro d k hk hd
  apply (pair_primitive h B e t _ _ ht hu).2 (r.deck d) k hk
  rw [← map_pow,← map_mul,hd]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
