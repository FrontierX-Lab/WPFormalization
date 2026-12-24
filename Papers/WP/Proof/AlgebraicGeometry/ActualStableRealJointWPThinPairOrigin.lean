import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftCriterion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling

/-! Every two distinct labels give the same primitive product argument after relabelling. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val

open Trinion.Walk

theorem hom {U V : SurfaceGroup} (f : Deck U →* Deck V)
    {x y : Deck U} (h : pslConjugateOrInverse x y) :
    pslConjugateOrInverse (f x) (f y) := by
  obtain ⟨d,hd|hd⟩ := h
  · exact ⟨f d,Or.inl (by rw [hd,map_mul,map_mul,map_inv])⟩
  exact ⟨f d,Or.inr (by rw [hd,map_mul,map_mul,map_inv,map_inv])⟩

theorem origin {g n : ℕ} (hg : 3 ≤ g) (hs : Stable g (n + 1))
    (L : Fin (n + 1) → ℝ) (hL : ∀ k, 0 ≤ L k) (i j : Fin (n + 1)) (hne : j ≠ i) :
    let Y := Leading.Fixed.mk g (n + 1) hs L hL
    ∀ a b : Deck Y.Source.val, pslConjugateOrInverse (Y.P.generator i) a →
      pslConjugateOrInverse (Y.P.generator j) b →
      InteriorWord Y (b*a) ∧ ∀ d : Deck Y.Source.val, ∀ m : ℕ, 2 ≤ m → d ^ m ≠ b*a := by
  intro Y a b ha hb
  let e := Equiv.swap i 0
  have hi : e i = 0 := Equiv.swap_apply_left _ _
  have hj : e j ≠ 0 := hi ▸ e.injective.ne hne
  have hh (u : Fin (n + 1)) (hu : u ≠ 0) : ∃ t, u = Fin.succ t := by
    cases u using Fin.cases
    · exact (hu rfl).elim
    next t => exact ⟨t,rfl⟩
  obtain ⟨t,ht⟩ := hh (e j) hj
  obtain ⟨F⟩ := nonempty_peripheralRelabelling Y.P e
  have hu (k : Fin Y.n) {c : Deck Y.Source.val}
      (hc : pslConjugateOrInverse (Y.P.generator k) c) :
      pslConjugateOrInverse (Y.P.generator (e k)) (F.deck c) :=
    pslConjugateOrInverse_equivalence.trans (F.peripheral k) (hom F.deck.toMonoidHom hc)
  have h₁ := hu i ha
  have h₂ := hu j hb
  rw [hi] at h₁
  rw [ht] at h₂
  obtain ⟨hd,hp⟩ := Mixed.origin_pair (g := g) (by omega) t _ _ h₁ h₂
  refine ⟨⟨fun h => hd.1 ?_,fun k h => hd.2 (e k) ?_⟩,fun d m hm h => hp (F.deck d) m hm ?_⟩
  · rw [← map_mul,h,map_one]
  · rw [← map_mul]
    exact hu k h
  rw [← map_pow,h,map_mul]

theorem interior {i j : Fin S.n} (hg : 3 ≤ S.g) (hne : j ≠ i)
    {a b : Deck Γ} (ha : pslConjugateOrInverse (S.P.generator i) a)
    (hb : pslConjugateOrInverse (S.P.generator j) b) :
    InteriorWord S (b*a) ∧ ∀ d : Deck Γ, ∀ m : ℕ, 2 ≤ m → d ^ m ≠ b*a := by
  rcases S with ⟨g,_|n,hs,L,hL⟩
  · exact Fin.elim0 i
  exact origin hg hs L hL i j hne a b ha hb

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
