import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairDefect

/-! Recover every prescribed tail of distinct pairs on the retained component. -/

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


variable {T : Fixed} {n : ℕ}

theorem count_remaining {L : List ℝ} (h : (List.ofFn S.L).Perm (0 :: 0 :: L))
    (h' : (List.ofFn T.L).Perm (1 :: L)) :
    Fintype.card (Bool ⊕ Cusp T) = Fintype.card (Cusp S) := by
  have ha := (h.map (fun k => if k = 0 then (1 : ℕ) else 0)).sum_eq
  have hb := (h'.map (fun k => if k = 0 then (1 : ℕ) else 0)).sum_eq
  simp only [List.map_ofFn,List.sum_ofFn,comp_apply,Finset.sum_boole,Nat.cast_id,
    List.map_cons,List.sum_cons,ite_true,one_ne_zero,ite_false] at ha hb
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_subtype,Fintype.card_subtype]
  omega

theorem remaining (a b : Cusp S) (hne : b ≠ a)
    (u : Cusp T ↪ Cusp S) (hu : ∀ k, (u k).val ≠ a.val ∧ (u k).val ≠ b.val)
    (hc : Fintype.card (Bool ⊕ Cusp T) = Fintype.card (Cusp S)) :
    ∀ c : Cusp S, c ≠ a → c ≠ b → ∃ d, u d = c := by
  let f : Bool ⊕ Cusp T → Cusp S := Sum.elim (fun z => if z then b else a) u
  have hi : Injective f := by
    rintro (x|x) (y|y) h
    · cases x <;> cases y <;> simp_all only [f,Sum.elim_inl,Bool.false_eq_true,
        ite_false,ite_true,hne.symm]
    · cases x
      · exact ((hu y).1 (congrArg Subtype.val h.symm)).elim
      exact ((hu y).2 (congrArg Subtype.val h.symm)).elim
    · cases y
      · exact ((hu x).1 (congrArg Subtype.val h)).elim
      exact ((hu x).2 (congrArg Subtype.val h)).elim
    exact congrArg Sum.inr (u.injective h)
  intro c ha hb
  obtain ⟨z|z,hz⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 c
  · cases z
    · exact (ha hz.symm).elim
    exact (hb hz.symm).elim
  exact ⟨z,hz⟩

theorem remove (A : Pairs S (n + 1)) (hne : A (0, true) ≠ A (0, false))
    (u : Cusp T ↪ Cusp S)
    (hu : ∀ k, (u k).val ≠ (A (0, false)).val ∧ (u k).val ≠ (A (0, true)).val)
    (hc : Fintype.card (Bool ⊕ Cusp T) = Fintype.card (Cusp S)) :
    ∃ B : Pairs T n, add (A (0, false)) (A (0, true)) hne u hu B = A := by
  have he (z : Fin n × Bool) : ∃ d, u d = A (z.1.succ,z.2) :=
    remaining _ _ hne u hu hc _ (A.injective.ne (by simp)) (A.injective.ne (by simp))
  choose v hv using he
  have hi : Injective v := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    have hf := A.injective (((hv _).symm.trans (congrArg u h)).trans (hv _))
    simpa using hf
  refine ⟨⟨v,hi⟩,Embedding.ext ?_⟩
  rintro ⟨x,i⟩
  cases x using Fin.cases
  · cases i <;> rfl
  next x => exact hv (x,i)

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
