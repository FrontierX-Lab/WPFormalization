import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy

/-! Actual reversal of the original raw axes, and exclusion of inverse
conjugacy for the same free SL action. No orientation bit is postulated. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.Geometry.ActualOrientedPrimitive
open WP.External.HyperbolicPacking
open HyperbolicModel HyperbolicModel.PrimitiveAxisBridge HyperbolicModel.Axial

variable (Γ : Subgroup SL(2, ℝ))

/-- Reverse the actual parametrized line and invert its actual deck element. -/
def reverseAxis (u : PrimitiveAxis (DeckGroup Γ) univ) :
    PrimitiveAxis (DeckGroup Γ) univ where
  deck := u.deck⁻¹
  axis t := u.axis (-t)
  isometry := u.isometry.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
  period := u.period
  period_pos := u.period_pos
  translates t := by
    apply u.deck.val.injective
    change u.deck.val (u.deck.val.symm (u.axis (-t))) = _
    rw [u.deck.val.apply_symm_apply, u.translates]
    congr 1
    ring
  in_domain _ := mem_univ _
  primitive := by
    intro v m hm heq
    apply u.primitive v⁻¹ m hm
    simpa only [inv_pow, inv_inv] using congrArg Inv.inv heq

@[simp] theorem reverseAxis_deck (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (reverseAxis Γ u).deck = u.deck⁻¹ := rfl

@[simp] theorem reverseAxis_period (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (reverseAxis Γ u).period = u.period := rfl

@[simp] theorem reverseAxis_reverse (u : PrimitiveAxis (DeckGroup Γ) univ) :
    reverseAxis Γ (reverseAxis Γ u) = u := by
  cases u
  simp only [reverseAxis, inv_inv, neg_neg]

variable [hfree : IsCancelSMul Γ ℍ]

/-- An actual positively translating element cannot be conjugate to its
inverse in the same freely acting group. The reversing conjugator would fix
the midpoint of its action on the actual axis. Discreteness is unnecessary. -/
theorem not_conjugate_inverse_of_axis (g c : Γ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P)
    (hg : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P)) :
    (c : Γ) * g * c⁻¹ ≠ g⁻¹ := by
  intro heq
  have hc : (c : SL(2, ℝ)) * (g : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹ =
      (g : SL(2, ℝ))⁻¹ := congrArg Subtype.val heq
  have hrev : Isometry (fun t : ℝ => a (-t)) := ha.comp
    (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
  have hca : Isometry (fun t => (c : SL(2, ℝ)) • a t) :=
    (isometry_smul ℍ (c : SL(2, ℝ))).comp ha
  have hct (t : ℝ) : (g : SL(2, ℝ))⁻¹ • ((c : SL(2, ℝ)) • a t) =
      (c : SL(2, ℝ)) • a (t + P) := by
    rw [← hc, mul_smul, mul_smul, inv_smul_smul, hg]
  obtain ⟨s, hs⟩ := HyperbolicModel.FreeLoops.axes_eq_shift (g : SL(2, ℝ))⁻¹
    (fun t : ℝ => a (-t)) (fun t => (c : SL(2, ℝ)) • a t) hrev hca P P hP hP
    (Uniqueness.inverse_axis_translates g a P hg) hct
  have hfix : (c : SL(2, ℝ)) • a (-s / 2) = a (-s / 2) := by
    rw [hs]
    congr 1
    ring
  have hcOne : c = 1 := by
    apply IsCancelSMul.right_cancel c 1 (a (-s / 2))
    change (c : SL(2, ℝ)) • a (-s / 2) = (1 : SL(2, ℝ)) • a (-s / 2)
    simpa only [one_smul] using hfix
  have hgi : (g : SL(2, ℝ))⁻¹ = (g : SL(2, ℝ)) := by simpa [hcOne] using hc.symm
  have hzero := Uniqueness.inverse_axis_translates g a P hg 0
  rw [hgi, hg] at hzero
  have hparam := ha.injective hzero
  linarith

/-- The original raw deck element has two genuinely distinct oriented
conjugacy classes. This is proved from its axis, not added as a field. -/
theorem raw_not_conjugate_inverse (u : PrimitiveAxis (DeckGroup Γ) univ)
    (b : DeckGroup Γ) : b * u.deck * b⁻¹ ≠ u.deck⁻¹ := by
  let g := (deckEquiv Γ).symm u.deck
  let c := (deckEquiv Γ).symm b
  have hdeck : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hg (t : ℝ) : (g : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [hdeck, deckEquiv_apply] using u.translates t
  intro h
  apply not_conjugate_inverse_of_axis Γ g c u.axis u.isometry u.period u.period_pos hg
  simpa only [map_mul, map_inv] using congrArg (deckEquiv Γ).symm h

end WP.Geometry.ActualOrientedPrimitive
