import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairRecognition

/-! Successive caps on the two opened labels and their exact axis restrictions. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

open Graft PairList Sweep Physical.Surgery
open Cutting WP.Analysis.DifferentialPolynomials
open ComplexEtale ComplexEtale.Forget
open Collision (stable_succ)

namespace TwoCaps

variable {g n : ℕ} (hs : 2 < 2 * g + n) (i j : Fin n) (R S : ℝ)

local notation "hs₁" => stable_succ hs
local notation "Z" => (0 : Fin n → ℝ)
local notation "Z₁" => (0 : Fin (n + 1) → ℝ)


def cap (i : Fin n) (R : ℝ) :=
  Drop.capVolume hs i 0 (R ^ 2 / 2)

def both :=
  cap hs₁ j.succ S - ∫ x in (0 : ℝ)..R,
    x * Drop.capVolume hs j (update Z i x) (S ^ 2 / 2)

theorem zero (i : Fin n) : cap hs i 0 = boundaryValue g (n + 1) 0 := by
  have hx : Drop.openedLengths i (Z) = 0 := by
    ext k
    cases k using Fin.cases <;> simp [Drop.openedLengths]
  rw [cap,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,Drop.cap_zero,hx]

theorem zero_left : both hs i j 0 S = cap hs₁ j.succ S := by
  rw [both,intervalIntegral.integral_same,sub_zero]

theorem opened (h : i ≠ j) (x : ℝ) :
    Drop.openedLengths j (update Z i x) = update Z₁ i.succ x := by
  have he : update (update Z i x) j 0 = update Z i x := by
    rw [← show update Z i x j = 0 from update_of_ne h.symm _ _,update_eq_self]
  rw [Drop.openedLengths,he]
  funext k
  cases k using Fin.cases
  · rw [update_of_ne (Fin.succ_ne_zero i).symm]
    rfl
  next k =>
    by_cases he' : k = i
    · simp [he']
    simp [he']

theorem zero_right (h : i ≠ j) : both hs i j R 0 = cap hs₁ i.succ R := by
  rw [both,zero,cap,Drop.cap_length_integral]
  have hx : Drop.openedLengths i.succ (Z₁) = 0 := by
    ext k
    cases k using Fin.cases <;> simp [Drop.openedLengths]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,Drop.cap_zero,opened i j h,hx]

theorem one (i : Fin n) :
    cap hs i R = boundaryValue g (n + 1) 0 -
      ∫ t in (0 : ℝ)..R, t * boundaryValue g n (update Z i t) := by
  have hx : Drop.openedLengths i (Z) = 0 := by
    ext k
    cases k using Fin.cases <;> simp [Drop.openedLengths]
  rw [cap,Drop.cap_length_integral,hx]


theorem corner (h : i ≠ j) :
    boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0 =
      boundaryValue g (n + 2) 0 - cap hs₁ i.succ R - cap hs₁ j.succ S + both hs i j R S := by
  let a := fun x : ℝ => x * boundaryValue g (n + 1) (update Z₁ i.succ x)
  let b := fun x : ℝ => x * boxIntegral (boundaryValue g n) [(j,S)] (update Z i x)
  have ha : Continuous a := continuous_id.mul
    ((show Continuous (boundaryValue g (n + 1)) by unfold boundaryValue; fun_prop).comp
      ((cont_update i.succ).comp (continuous_const.prodMk continuous_id)))
  have hb : Continuous b := continuous_id.mul
    ((box_cont (show Continuous (boundaryValue g n) by unfold boundaryValue; fun_prop)
      [(j,S)]).comp ((cont_update i).comp (continuous_const.prodMk continuous_id)))
  have he (x : ℝ) :
      x * Drop.capVolume hs j (update Z i x) (S ^ 2 / 2) = a x - b x := by
    rw [Drop.cap_length_integral,opened i j h,mul_sub]
    rfl
  rw [both,one hs₁ R i.succ]
  simp_rw [he]
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable 0 R) (hb.intervalIntegrable 0 R)]
  change (∫ x in (0 : ℝ)..R, b x) = boundaryValue g (n + 2) 0 -
    (boundaryValue g (n + 2) 0 - ∫ x in (0 : ℝ)..R, a x) - cap hs₁ j.succ S +
      (cap hs₁ j.succ S - ((∫ x in (0 : ℝ)..R, a x) - ∫ x in (0 : ℝ)..R, b x))
  ring

end TwoCaps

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

open Sweep WP.V5.Local.Statements
attribute [local instance] Graft.disc Graft.free

theorem first_only {i j : Fin S.n} {w : S.Words} (h : Ends S i j w)
    (hg : 3 ≤ S.g) {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2) {T : Fixed}
    (e : T.Words → S.Words) :
    {x : S.Q | pairMoment i j x < R ^ 2 / 2} = event (graft w R e univ) := by
  ext x
  let y := S.section_exists.choose x
  have he := moment i j hr hl y
  unfold y at he
  rw [S.section_exists.choose_spec.2] at he
  refine he.trans ((first_orbit h hg hl y).trans ?_)
  change _ ↔ ∃ a : S.G, Graft.lengths y (a • w) ∈ Ioo 0 R ∧
    (fun t => Graft.lengths y (a • e t)) ∈ (univ : Graft.Tests T)
  simp only [mem_univ,and_true]

variable {g n : ℕ} (hg : 3 ≤ g) (i : Fin n)
local notation "X" => root hg (n + 1)

theorem marginal {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound)
    (a b : Fin (n + 1)) (hne : b ≠ a) :
    ((X).ν {x | pairMoment a b x < R ^ 2 / 2}).toReal = intervalMass g i 0 R := by
  have hi : (X).L a = 0 := rfl
  have hj : (X).L b = 0 := rfl
  have hp := root_perm hg [(i,R)]
  let T := rest 0 i 0
  have hp' := hp.trans (source_perm (L := 0) (i := i) 0 rfl)
  have hd : 0 < pantsDimension g (n + 1) := by unfold pantsDimension; omega
  obtain ⟨w,h⟩ := choose_ends (S := X) hd a b hne
  obtain ⟨Y⟩ := (based_at h.realized.some (h.root _)
    (Or.inl (cusp _ ⟨_,h.other h.realized.some⟩)) (by decide)).polar
  let K := Y.cut
  obtain ⟨B,hB⟩ := Graft.boundary hp' hi hj hne
  have h' : Ends (X) a (B.get (Sweep.slot T)).val w := by rwa [hB]
  obtain ⟨P,hP⟩ := h'.schedule B (Sweep.slot T) K
  let _ := Graft.disc (S := X)
  let _ := Graft.free (S := X)
  let M := (has_markings
    (classicalLift (Deck (X).Source.val) (X).Source.val.property.2) K P).some
  have e := evaluate_cons (q := []) (l := i) K P hi hj h hr hb hP.root Y.supported M
    (.nil _) (Graft.terminal (Nat.zero_lt_of_lt i.isLt) _ (genus K P)) (by simp)
  rw [first_only h hg hr hl (link K P M)]
  exact (e (Graft.profile (X)) 0 (fun _ _ => rfl) hp).trans
    (box_actual hg (Nat.zero_lt_of_lt i.isLt) [(i,R)]
      (by intro z hz; obtain rfl := List.mem_singleton.mp hz; exact hr)
      0 (fun _ => le_rfl)).symm

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
