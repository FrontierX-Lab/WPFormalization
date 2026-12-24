import Papers.WP.Proof.Local.TightFillingDeck

/-! The filled word equivalence is actual unoriented conjugacy on the closed surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
open Filling Filling.Developing

variable {R S : CofiniteSurfaceGroup} {g n : ℕ}
  (P : PeripheralSystem R.val (0 + n)) (Q : PeripheralSystem S.val 0)
  (D : ReferencePants R P g) (D' : ReferencePants S Q g)

open Protected WP.V5.Local.BorderedSource

local notation "N₀" => Subgroup.normalClosure
  (range fun j : Fin n => P.generator (Fin.natAdd 0 j))

def Reads (M : Plane R.val S.val) : Prop :=
  ∀ a b : Deck R.val,
    cappedWord (p := 0) (k := n) P (referenceUnorientedWord a) =
      cappedWord (p := 0) (k := n) P (referenceUnorientedWord b) ↔
    pslConjugateOrInverse (M.deck a) (M.deck b)

theorem reads (M : Plane R.val S.val) (hk : ∀ d, M.deck d = 1 ↔ d ∈ N₀) : Reads P M := by
  have he (a b : Deck R.val) : a * b⁻¹ ∈ (N₀) ↔ M.deck a = M.deck b := by
    rw [← hk, map_mul, map_inv, mul_inv_eq_one]
  let u : Quot (fillRelation (p := 0) (k := n) P) → ReferenceUnorientedWord S :=
    Quot.lift (fun a => referenceUnorientedWord (M.deck a)) (by
      intro a b h
      rcases h with ⟨c, h | h⟩ | h
      · apply Quot.sound
        exact ⟨M.deck c, Or.inl (by rw [h, map_mul, map_mul, map_inv])⟩
      · apply Quot.sound
        exact ⟨M.deck c, Or.inr (by rw [h, map_mul, map_mul, map_inv, map_inv])⟩
      exact congrArg referenceUnorientedWord ((he a b).mp h))
  intro a b
  constructor
  · intro h
    exact pslConjugateOrInverse_equivalence.eqvGen_iff.mp
      (Quot.eqvGen_exact (show referenceUnorientedWord (M.deck a) =
        referenceUnorientedWord (M.deck b) from congrArg u h))
  rintro ⟨c, h⟩
  obtain ⟨d,rfl⟩ := M.onto c
  change Quot.mk (fillRelation (p := 0) (k := n) P) a = Quot.mk _ b
  rcases h with h | h
  · refine Eq.trans (Quot.sound (Or.inl ⟨d, Or.inl rfl⟩ :
        fillRelation (p := 0) (k := n) P a (d * a * d⁻¹))) ?_
    exact Quot.sound (Or.inr ((he _ _).mpr (by rw [h, map_mul, map_mul, map_inv])))
  refine Eq.trans (Quot.sound (Or.inl ⟨d, Or.inr rfl⟩ :
      fillRelation (p := 0) (k := n) P a (d * a⁻¹ * d⁻¹))) ?_
  exact Quot.sound (Or.inr ((he _ _).mpr (by rw [h, map_mul, map_mul, map_inv, map_inv])))

include D D' in
theorem exists_reads : ∃ M : Plane R.val S.val, Reads P M := by
  obtain ⟨M, h, hh⟩ := exists_plane P Q D D'
  refine ⟨M, reads P M ?_⟩
  have hn : (N₀) ≤ M.deck.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact h _
  let φ := QuotientGroup.mk' (N₀)
  have hp (i : Fin (0 + n)) : φ (P.generator i) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    let j : Fin n := ⟨i.val, by omega⟩
    exact Subgroup.subset_normalClosure ⟨j, congrArg P.generator (Fin.ext (by simp [j]))⟩
  exact fun d => ⟨fun hd => (QuotientGroup.eq_one_iff _).mp (hh _ φ hp d hd),
    fun hd => hn hd⟩

end WP.V5.GenuineChildCut.TightFill
