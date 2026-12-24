import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortPants
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen

/-! Actual cuff readings in one FN decomposition for every active pair. -/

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

local notation "h₂" => stable_succ (stable_succ h)
local notation "P₂" => actualWPPeripheral g (n + 2) h₂
local notation "β₂" => Deck (Subtype.val (actualWPReference g (n + 2) h₂))

open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift
open Physical Physical.Surgery ShortExit
local notation "R₂" => actualWPReference g (n + 2) h₂
local notation "d₂" => WP.dimension g (n + 2)
local notation "S₂" => (Leading.Fixed.mk g (n + 2) h₂ 0 (fun _ => le_rfl))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 2) (stable_succ (stable_succ h))) 0)
variable {κ : Type} [Finite κ]

theorem active_pants (p q : κ → Fin (n + 2)) (hp : ∀ i, p i ≠ q i)
    (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 2) (hm : R ≤ bound)
    (hc : ∀ i, pairMoment (p i) (q i) (toModuli ρ) < R ^ 2 / 2) :
    ∃ (D : ReferencePants (R₂) (P₂) g) (I : κ ↪ Fin d₂),
      Nonempty (ClassicalFNCoordinates D 0) ∧
      ∀ᶠ σ in 𝓝 ρ, ∀ i, cuff D (I i) (toMarkedClass σ) ^ 2 / 2 =
        pairMoment (p i) (q i) (toModuli σ) := by
  choose a b ha hb hL _ using fun i => short_moment h₁ ρ _ _ hr hr' hm (hc i)
  obtain ⟨D,I,hI⟩ := short_pants h ρ p q hp hd a b ha hb fun i =>
    ⟨(hL i).1,(hL i).2.trans_le hr'⟩
  obtain ⟨F⟩ := Leading.Fixed.exists_chart (S := (S₂)) D
  refine ⟨D,I,⟨F⟩,eventually_all.mpr fun i => ?_⟩
  have hl := continuous_pair_word ρ (b i * a i) (hL i).1.ne'
  filter_upwards [hl.continuousAt.eventually (isOpen_Ioo.mem_nhds (hL i))] with σ hs
  have he : cuff D (I i) (toMarkedClass σ) = physicalLength (σ.val.hom (b i * a i)) := by
    rw [← coords_cuff F,coords_length, hI]
  rw [he]
  exact brief_moment h₁ σ _ _ _ _ (ha i) (hb i) ⟨hs.1,hs.2.le.trans hm⟩
    (hs.2.le.trans hr')


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
