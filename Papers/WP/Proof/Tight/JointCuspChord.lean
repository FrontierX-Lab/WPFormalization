import Papers.WP.Proof.Tight.JointCuspArcs

/-! Outermost consecutive intersection intervals of a developed chamber. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.GenuineChildCut.CuspChord
open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.Representation
open WP.V5.BoundaryRelabelProposal CuspRun CuspHits CuspReturning CuspSecant CuspPassage

variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)
local notation "B" => CuspGuard.singleton b.val
variable (c : Vertex Γ (CuspGuard.singleton b.val)) (H : C(ℍ, ℂ))
local notation "C₀" => componentRegion Γ (B) c
local notation "π" => projection Γ
local notation "τ" => b.val.period
open CuspAtlas WP.V5.Local.BorderedSource

theorem choose (hH : Coordinates b c H) (hN : Nontrivial (DownstairsVertex Γ (B)))
    (hc : range b.val.axis ⊆ frontier (C₀))
    (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck) (hne : (times b a).Nonempty) :
    ∃ (d : Deck Γ) (s t u v : ℝ), Port a b c d s t ∧
      (Clear b a u v ∨ Clear b a v u) ∧
      H (lift a d s) = (u : ℂ) ∧ H (lift a d t) = (v : ℂ) := by
  have ha : ¬ pslConjugateOrInverse a.val.deck b.val.deck :=
    fun hh => h (pslConjugateOrInverse_equivalence.symm hh)
  obtain ⟨x, y, ⟨hxy, d, s, t, hd, he⟩, ht, hg⟩ :=
    CuspInnermost.choose (times b a) (Edge a b c H) (CuspHits.finite b a ha)
      (CuspArcs.cover a b c H hH hN hc h) (fun _ _ h => h.1)
      (CuspArcs.endpoints a b c H hH) (distinct a b c H hH)
      (CuspArcs.no_interlace a b c H hH) hne (τ) b.val.period_pos
      (CuspArcs.shift a b c H hH hN hc)
  have hclear : Clear b a x y := ⟨hxy, ht, hg⟩
  obtain ⟨u, v, hu, hv, huv⟩ := CuspArcs.interval_ends a b c H hH d s t hd
  rw [Endset, hu, hv] at he
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have h' := ordered hlt hxy he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨d, s, t, _, _, hd, Or.inl hclear, hu, hv⟩
  rw [Set.pair_comm] at he
  have h' := ordered hgt hxy he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
  exact ⟨d, s, t, _, _, hd, Or.inr hclear, hu, hv⟩

theorem close (hH : Coordinates b c H) (hN : Nontrivial (DownstairsVertex Γ (B)))
    (hc : range b.val.axis ⊆ frontier (C₀))
    (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck) (hne : (times b a).Nonempty) :
    ∃ (d e k : Deck Γ) (s t u v : ℝ), Clear a b s t ∧
      (Clear b a u v ∨ Clear b a v u) ∧
      lift a d t = (e : PSL2) • b.val.axis v ∧
      lift a d s = (k : PSL2) • (e : PSL2) • b.val.axis u ∧
      componentAction Γ (B) k c = c ∧ ∀ z, H ((k : PSL2) • z) = H z := by
  obtain ⟨d, s, t, u, v, hd, hclear, hu, hv⟩ := choose a b c H hH hN hc h hne
  obtain ⟨e, he, _, hE⟩ := hH.2.2.2.2 _ _ ((hH.1 v).trans hv.symm)
  obtain ⟨k, hk, hK, hK'⟩ := hH.2.2.2.2 _ _ (((hE (b.val.axis u)).trans (hH.1 u)).trans hu.symm)
  exact ⟨d, e, k, s, t, u, v, hd.2, hclear, he.symm, hk.symm, hK, hK'⟩

end WP.V5.GenuineChildCut.CuspChord
end
