import Papers.WP.Proof.Tight.JointTightShortArc
import Papers.WP.Proof.Local.TightPowerSegments

/-! A strict primitive minimum is still primitive after filling. A hit on
a different capped class therefore gives an embedded connecting arc. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightHit
open Set Function TightFill TightShortArc
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CutTree
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.CuspLabels

variable {Λ Δ : SurfaceGroup} (M : Cover Λ Δ)
    (hfin : ShortSpectrum Λ) (hax : Axes M)
    (hpos : ∀ d : Deck Δ, d ≠ 1 → IsAxial (d : PSL2))

def Strict (a : PSLAxis Λ) : Prop :=
  M.deck a.deck ≠ 1 ∧ ∀ u : Deck Λ, M.deck u = M.deck a.deck →
    physicalLength (u : PSL2) ≤ a.period → pslConjugateOrInverse u a.deck

include hfin hax hpos in
lemma minimum (d : Deck Δ) (hd : d ≠ 1) :
    ∃ b : Deck Λ, M.deck b = d ∧ 0 < physicalLength (b : PSL2) ∧
      ∀ u : Deck Λ, M.deck u = d → physicalLength (b : PSL2) ≤ physicalLength (u : PSL2) := by
  have pos (b : Deck Λ) (hb : M.deck b = d) : 0 < physicalLength (b : PSL2) := by
    obtain ⟨f,hf,T,hT,he⟩ := hax b (hb.symm ▸ hpos d hd)
    exact hT.trans_eq (pslWaistLength_eq_period _ f hf T hT he).symm
  obtain ⟨u, hu⟩ := M.onto d
  let B := physicalLength (u : PSL2)
  let S := {t : ℝ | t ≤ B ∧ ∃ b : Deck Λ, M.deck b = d ∧ physicalLength (b : PSL2) = t}
  have hS : S.Finite := by
    apply (hfin B).subset
    rintro t ⟨ht, b, hb, he⟩
    exact ⟨b, pos b hb, he, ht⟩
  obtain ⟨t, ⟨ht,b,hb,he⟩, hm⟩ := Set.exists_min_image S id hS ⟨B, le_rfl, u, hu, rfl⟩
  refine ⟨b, hb, pos b hb, fun v hv => he.trans_le ?_⟩
  by_cases hl : physicalLength (v : PSL2) ≤ B
  · exact hm _ ⟨hl, v, hv, rfl⟩
  exact ht.trans (le_of_not_ge hl)

include hfin hax hpos in
theorem primitive (a : PSLAxis Λ) (ha : Strict M a) : IsPrimitiveDeck Δ (M.deck a.deck) := by
  refine ⟨ha.1, ?_⟩
  intro d n hn he
  have hd : d ≠ 1 := fun h => ha.1 (by rw [← he, h, one_pow])
  obtain ⟨b, hb, hp, hmin⟩ := minimum M hfin hax hpos d hd
  have hl := power_bound M hfin hax d hd (axial_pow _ (hpos d hd)) _ hp hmin n a.deck he.symm
  have hT := pslWaistLength_eq_period _ a.axis a.isometry _ a.period_pos a.translates
  obtain ⟨f, hf, T, hT', ht⟩ := hax b (hb.symm ▸ hpos d hd)
  have hL : physicalLength ((b ^ n : Deck Λ) : PSL2) ≤ a.period := by
    refine le_trans ?_ (hl.trans_eq hT)
    refine (length_le_move _ (f 0)).trans_eq ?_
    rw [Subgroup.coe_pow, step_pow ht, hf.dist_eq, Real.dist_eq, zero_add, zero_sub,
      abs_neg, abs_of_pos (by positivity)]
    exact congrArg (fun w : ℝ => (n : ℝ) * w) (pslWaistLength_eq_period _ f hf T hT' ht).symm
  obtain ⟨c,hc | hc⟩ := ha.2 (b ^ n) (by rw [map_pow, hb, he]) hL
  · apply a.primitive (c * b * c⁻¹) n hn
    rw [hc]
    exact (map_pow (MulAut.conj c) b n).symm
  apply a.primitive (c * b⁻¹ * c⁻¹) n hn
  rw [hc, ← inv_pow]
  exact map_pow (MulAut.conj c) b⁻¹ n |>.symm

lemma powers (a b : Deck Δ) (ha : IsPrimitiveDeck Δ a) (m : ℤ) (he : b ^ m = a) :
    a = b ∨ a = b⁻¹ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at he
    cases k with
    | zero => exact (ha.1 (by simpa using he.symm)).elim
    | succ k =>
      cases k with
      | zero => exact Or.inl (by simpa using he.symm)
      | succ k => exact (ha.2 _ _ (by omega) he).elim
  rw [zpow_neg, zpow_natCast, ← inv_pow] at he
  cases k with
  | zero => exact (ha.1 (by simpa using he.symm)).elim
  | succ k =>
    cases k with
    | zero => exact Or.inr (by simpa using he.symm)
    | succ k => exact (ha.2 _ _ (by omega) he).elim

variable {r : ℕ} (A : Fin r → PSLAxis Λ) (hA : IsSimpleCut Λ A)

theorem separated (W : LiftedWall Λ A) (y : Deck Λ)
    (hy : IsPrimitiveDeck Δ (M.deck y))
    (hn : ∀ i, ¬pslConjugateOrInverse (M.deck (A i).deck) (M.deck y)) :
    Apart A M.deck.ker W (moveWall Λ A y W) := by
  intro d hd he
  have h : d⁻¹ * y ∈ wallStabilizer Λ A W := by
    rw [mem_wallStabilizer_iff_move, compose, ← he, ← compose, inv_mul_cancel, move_one]
  obtain ⟨i,g,hg⟩ := W.property
  rw [wallStabilizer_eq_primitive_zpowers Λ A W i g hg] at h
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h
  have hb := congrArg M.deck hm
  change M.deck d = 1 at hd
  rw [map_zpow, map_mul, map_mul, map_inv, map_mul, map_inv, hd, inv_one, one_mul] at hb
  apply hn i
  refine ⟨M.deck g, ?_⟩
  rcases powers _ _ hy m hb with h | h
  · exact Or.inl h
  exact Or.inr (by rw [h]; group)

include hA in
theorem by_distance (W : LiftedWall Λ A) (x : ℍ) (hx : x ∈ W.val) (y : Deck Λ)
    (hy : IsPrimitiveDeck Δ (M.deck y))
    (hn : ∀ i, ¬pslConjugateOrInverse (M.deck (A i).deck) (M.deck y)) :
    Arc A M.deck.ker (dist x ((y : PSL2) • x)) :=
  of_pair A hA M.deck.ker _ _ (separated M A W y hy hn) _ _ hx ⟨_, hx, rfl⟩

include hA hfin hax hpos in
theorem hit (a : PSLAxis Λ) (ha : Strict M a)
    (hn : ∀ i, ¬pslConjugateOrInverse (M.deck (A i).deck) (M.deck a.deck))
    (hh : (TightTurn.hits A a).Nonempty) :
    Arc A M.deck.ker a.period := by
  obtain ⟨s,hs⟩ := hh
  obtain ⟨W, hw⟩ := TightTurn.some_wall A a hs
  have h := by_distance M A hA W _ hw _ (primitive M hfin hax hpos a ha) hn
  rw [a.translates, a.isometry.dist_eq, Real.dist_eq, abs_sub_comm, add_sub_cancel_left,
    abs_of_pos a.period_pos] at h
  exact h

end WP.V5.GenuineChildCut.TightHit
end
