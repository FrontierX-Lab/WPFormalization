import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAllPants
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckExtension

/-! Simultaneously place short marked waist words in a genuine reference pants decomposition. -/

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

theorem short_pants (p q : κ → Fin (n + 2)) (hp : ∀ i, p i ≠ q i)
    (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j) (a b : κ → β₂)
    (ha : ∀ i, pslConjugateOrInverse ((P₂).generator (p i)) (a i))
    (hb : ∀ i, pslConjugateOrInverse ((P₂).generator (q i)) (b i))
    (hl : ∀ i, physicalLength (ρ.val.hom (b i * a i)) ∈ Ioo 0 (1 / 2)) :
    ∃ (D : ReferencePants (R₂) (P₂) g) (I : κ ↪ Fin d₂),
      ∀ i, (D.axis (I i)).deck = b i * a i := by
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let w := fun i => b (e.symm i) * a (e.symm i)
  have hw (i) := pair_native h₁ _ _ (hp (e.symm i)) _ _ (ha _) (hb _)
  have he (i j) (hij : i ≠ j) : ¬ pslConjugateOrInverse (w i) (w j) := by
    obtain ⟨hu,hv⟩ := hd _ _ (e.symm.injective.ne hij)
    exact pair_separate h _ _ _ _ (hp _) hu hv (hp _) _ _ _ _
      (ha _) (hb _) (ha _) (hb _)
  obtain ⟨A,hA,hA'⟩ := short_family ρ w
    (fun i => native_axial (S := (S₂)) (hw i).1 (hw i).2)
    (fun i => (hw i).2)
    (fun i => (realize_length h₁ ρ (w i) (hl (e.symm i)).1).1)
    (fun i => (hl (e.symm i)).2) he
  let R := (R₂)
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let D := actualWPPants g (n + 2) h₂
  have hh := actual_original_simple_cut_rank_le_pants_dimension l D A hA
  let J : Fin (Fintype.card κ) ↪ Fin d₂ := Fin.castLEEmb hh
  obtain ⟨E,hE,_⟩ := exists_actual_reference_pants_extending_simple_cut R l (P₂) D A hA J
  refine ⟨E,e.toEmbedding.trans J,fun i => ?_⟩
  change (E.axis (J (e i))).deck = _
  exact (congrArg PSLAxis.deck (hE (e i))).trans
    ((hA' (e i)).trans (by simp only [w,Equiv.symm_apply_apply]))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
