import Papers.WP.Proof.Geometry.HyperbolicSimpleAxisIntersection

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots Axial.Uniqueness PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Equality on the projected axis of an original simple lift is exactly an
integer-period identification; this direction does not restrict the origins
of the two real parameters. -/
theorem projected_hyperbolicAxis_congruence
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ)
    (s t : ℝ) (he : OrbitSurface.projection Γ (hyperbolicAxis γ hγ s) =
      OrbitSurface.projection Γ (hyperbolicAxis γ hγ t)) :
    ∃ n : ℤ, t = s + n * translationLength (γ : SL(2, ℝ)) := by
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (b : SL(2, ℝ)) • hyperbolicAxis γ hγ s = hyperbolicAxis γ hγ t at hb
  obtain ⟨n, hn⟩ := simple_axis_intersection_deck_power Γ f hsimple F hF γ hend hγ hp
    b t s hb.symm
  rw [hn, Subgroup.coe_zpow, zpow_smul_axis _ _ _ (hyperbolicAxis_translates γ hγ)] at hb
  exact ⟨n, ((isometry_hyperbolicAxis γ hγ).injective hb).symm⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Actual conjugation and an arbitrary change of axis origin preserve the
integer-period criterion. Both periods are proved equal by their actual
translation lengths. -/
theorem projected_axis_congruence_of_conjugate (g k c : Γ)
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b) (P Q : ℝ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hga : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P))
    (hkb : ∀ t, (k : SL(2, ℝ)) • b t = b (t + Q))
    (hconj : k = c * g * c⁻¹)
    (hcong : ∀ s t, OrbitSurface.projection Γ (a s) = OrbitSurface.projection Γ (a t) →
      ∃ n : ℤ, t = s + n * P) :
    ∀ s t, OrbitSurface.projection Γ (b s) = OrbitSurface.projection Γ (b t) →
      ∃ n : ℤ, t = s + n * Q := by
  have hc : (k : SL(2, ℝ)) = (c : SL(2, ℝ)) * g * (c : SL(2, ℝ))⁻¹ :=
    congrArg Subtype.val hconj
  have hca : Isometry (fun t => (c : SL(2, ℝ)) • a t) := (isometry_smul ℍ _).comp ha
  have htrans (t : ℝ) : (k : SL(2, ℝ)) • ((c : SL(2, ℝ)) • a t) =
      (c : SL(2, ℝ)) • a (t + P) := by
    rw [hc, mul_smul, mul_smul, inv_smul_smul, hga]
  obtain ⟨r, hr⟩ := axes_eq_shift k _ b hca hb P Q hP hQ htrans hkb
  have hPQ : P = Q := period_eq_of_conjugate_or_inverse g k a b ha hb P Q hP hQ
    hga hkb ⟨c, Or.inl hc⟩
  intro s t he
  rw [hr, hr] at he
  have he' : OrbitSurface.projection Γ (a (s + r)) = OrbitSurface.projection Γ (a (t + r)) :=
    (OrbitSurface.projection_smul Γ c (a (s + r))).symm.trans
      (he.trans (OrbitSurface.projection_smul Γ c (a (t + r))))
  obtain ⟨n, hn⟩ := hcong _ _ he'
  refine ⟨n, ?_⟩
  rw [← hPQ]
  linarith only [hn]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Reversing the actual axis changes the signed integer in the period
criterion; it does not change the primitive length. -/
theorem projected_axis_congruence_of_conjugateOrInverse (g k : Γ)
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b) (P Q : ℝ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hga : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P))
    (hkb : ∀ t, (k : SL(2, ℝ)) • b t = b (t + Q))
    (hrel : ∃ c : Γ, k = c * g * c⁻¹ ∨ k = c * g⁻¹ * c⁻¹)
    (hcong : ∀ s t, OrbitSurface.projection Γ (a s) = OrbitSurface.projection Γ (a t) →
      ∃ n : ℤ, t = s + n * P) :
    ∀ s t, OrbitSurface.projection Γ (b s) = OrbitSurface.projection Γ (b t) →
      ∃ n : ℤ, t = s + n * Q := by
  obtain ⟨c, hc | hc⟩ := hrel
  · exact projected_axis_congruence_of_conjugate Γ g k c a b ha hb P Q hP hQ hga hkb hc hcong
  · apply projected_axis_congruence_of_conjugate Γ g⁻¹ k c (fun t => a (-t)) b
      (ha.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))) hb P Q hP hQ
      (inverse_axis_translates g a P hga) hkb hc
    intro s t he
    obtain ⟨n, hn⟩ := hcong (-s) (-t) he
    refine ⟨-n, ?_⟩
    simp only [Int.cast_neg]
    linarith only [hn]

omit [DiscreteTopology Γ] in
/-- The period criterion is independent of the original raw axis chosen in
the actual unoriented primitive conjugacy class. -/
theorem primitiveAxis_congruence_of_relation
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hrel : conjugateOrInverse u.deck v.deck)
    (hu : ∀ s t, OrbitSurface.projection Γ (u.axis s) = OrbitSurface.projection Γ (u.axis t) →
      ∃ n : ℤ, t = s + n * u.period) :
    ∀ s t, OrbitSurface.projection Γ (v.axis s) = OrbitSurface.projection Γ (v.axis t) →
      ∃ n : ℤ, t = s + n * v.period := by
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  apply projected_axis_congruence_of_conjugateOrInverse Γ γ δ u.axis v.axis
    u.isometry v.isometry u.period v.period u.period_pos v.period_pos
  · intro t
    have h := u.translates t
    rw [show u.deck = deckEquiv Γ γ from ((deckEquiv Γ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at h
    exact h
  · intro t
    have h := v.translates t
    rw [show v.deck = deckEquiv Γ δ from ((deckEquiv Γ).apply_symm_apply v.deck).symm,
      deckEquiv_apply] at h
    exact h
  · exact conjugateOrInverse_pullback Γ hrel
  · exact hu

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A genuine integer-period identification criterion implies injectivity
on the required half-open interval. -/
theorem injOn_Ico_of_period_congruence {X : Type*} (p : ℝ → X) (P : ℝ) (hP : 0 < P)
    (hcong : ∀ s t, p s = p t → ∃ n : ℤ, t = s + n * P) : Set.InjOn p (Ico 0 P) := by
  intro s hs t ht he
  obtain ⟨n, hn⟩ := hcong s t he
  have hnlt : (n : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hP).mp
    nlinarith only [hn, hs.1, ht.2]
  have hngt : (-1 : ℝ) < (n : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hP).mp
    nlinarith only [hn, hs.2, ht.1]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hnlt
    have h2 : -1 < n := by exact_mod_cast hngt
    omega
  simpa only [hn0, Int.cast_zero, zero_mul, add_zero] using hn.symm

end WP.Geometry.HyperbolicModel.FreeLoops
