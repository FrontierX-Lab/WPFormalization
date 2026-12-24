import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairNative

/-! Forgetting one cusp distinguishes two waist classes sharing neither endpoint or just one. -/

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

theorem pair_separate_first (i j k : Fin (n + 1)) (hjk : j ≠ k) (a b c d : β₂)
    (ha : pslConjugateOrInverse ((P₂).generator 0) a)
    (hb : pslConjugateOrInverse ((P₂).generator i.succ) b)
    (hc : pslConjugateOrInverse ((P₂).generator j.succ) c)
    (hd : pslConjugateOrInverse ((P₂).generator k.succ) d) :
    ¬ pslConjugateOrInverse (b * a) (d * c) := by
  obtain ⟨q,hq,hq'⟩ := delete_hom h₁
  have hh := (pair_native h j k hjk _ _ (hq' j c hc) (hq' k d hd)).1.2 i
  rintro ⟨u,hu⟩
  apply hh
  apply (@pslConjugateOrInverse_equivalence (actualWPReference g (n + 1) h₁).val).trans
    (hq' i b hb)
  refine ⟨q u,?_⟩
  rcases hu with hu|hu
  · exact Or.inl (by simpa only [map_mul,map_inv,hq a ha,mul_one] using congrArg q hu)
  exact Or.inr (by simpa only [map_mul,map_inv,hq a ha,mul_one] using congrArg q hu)

theorem pair_separate (i j k l : Fin (n + 2)) (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hkl : k ≠ l) (a b c d : β₂)
    (ha : pslConjugateOrInverse ((P₂).generator i) a)
    (hb : pslConjugateOrInverse ((P₂).generator j) b)
    (hc : pslConjugateOrInverse ((P₂).generator k) c)
    (hd : pslConjugateOrInverse ((P₂).generator l) d) :
    ¬ pslConjugateOrInverse (b * a) (d * c) := by
  let p := Equiv.swap i 0
  obtain ⟨r⟩ := nonempty_peripheralRelabelling (P₂) p
  have eq := @pslConjugateOrInverse_equivalence (actualWPReference g (n + 2) h₂).val
  have hu := eq.trans (r.peripheral i) (pslConjugateOrInverse_map r.deck ha)
  have hi : p i = 0 := Equiv.swap_apply_left _ _
  rw [hi] at hu
  have ee (t : Fin (n + 2)) (ht : i ≠ t) (e : β₂)
      (he : pslConjugateOrInverse ((P₂).generator t) e) :
      ∃ u : Fin (n + 1), u.succ = p t ∧
        pslConjugateOrInverse ((P₂).generator u.succ) (r.deck e) := by
    obtain ⟨u,hh⟩ := Fin.exists_succ_eq_of_ne_zero
      (show p t ≠ 0 from hi ▸ p.injective.ne ht.symm)
    refine ⟨u,hh,?_⟩
    rw [hh]
    exact eq.trans (r.peripheral t) (pslConjugateOrInverse_map r.deck he)
  obtain ⟨s,_,hs⟩ := ee j hij b hb
  obtain ⟨t,ht,ht'⟩ := ee k hik c hc
  obtain ⟨u,hy,hy'⟩ := ee l hil d hd
  have htu : t ≠ u := fun he => p.injective.ne hkl
    (ht.symm.trans ((congrArg Fin.succ he).trans hy))
  intro he
  apply pair_separate_first h s t u htu _ _ _ _ hu hs ht' hy'
  simpa only [map_mul] using pslConjugateOrInverse_map r.deck he


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
