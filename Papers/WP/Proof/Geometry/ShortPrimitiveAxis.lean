import Papers.WP.Proof.Geometry.HyperbolicNormalizer
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicThin
open HyperbolicMargulis HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open PrimitiveRoots PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- For a short actual primitive axis, a deck translate can meet it only
through a power of the primitive period element. No simplicity is assumed. -/
theorem power_of_short_axis_intersection (γ : Γ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (hshort : P < 1/2)
    (htrans : ∀ t, (γ : SL(2, ℝ)) • a t=a (t+P))
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ)
    (b : Γ) (s t : ℝ) (he : a s=(b : SL(2, ℝ)) • a t) : ∃ n : ℤ, b=γ^n := by
  have hhyper : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| :=
    hyperbolic_of_positive_axis γ a ha P hP htrans
  have hdist (r : ℝ) : dist (a r) ((γ : SL(2, ℝ)) • a r)=P := by
    rw [htrans, ha.dist_eq, Real.dist_eq]
    rw [show r-(r+P)= -P by ring, abs_neg, abs_of_pos hP]
  have hs : dist (a s) (((b*γ*b⁻¹ : Γ) : SL(2, ℝ)) • a s) < 1/2 := by
    rw [he]
    change dist ((b : SL(2, ℝ)) • a t)
      (((b : SL(2, ℝ))*(γ : SL(2, ℝ))*(b : SL(2, ℝ))⁻¹) • ((b : SL(2, ℝ)) • a t)) < _
    simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq]
    rwa [hdist]
  have hc := deck_commute_of_small_displacement Γ γ (b*γ*b⁻¹) (a s)
    (by rwa [hdist]) hs
  have hb := commute_of_commute_conjugate_hyperbolic Γ b γ hhyper hc
  exact (commute_iff_zpow_of_primitive_root Γ γ γ hhyper hp 1 (by norm_num) (by simp) b).mp hb

/-- Half-open-period injectivity follows from actual small displacement
and primitivity, not from an input simple loop. -/
theorem short_axis_injOn (γ : Γ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (hshort : P < 1/2)
    (htrans : ∀ t, (γ : SL(2, ℝ)) • a t=a (t+P))
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ) :
    Set.InjOn (OrbitSurface.projection Γ ∘ a) (Ico 0 P) := by
  intro s hs t ht he
  obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (b : SL(2, ℝ)) • a s=a t at hb
  obtain ⟨n,hn⟩ := power_of_short_axis_intersection Γ γ a ha P hP hshort htrans hp b t s hb.symm
  have he' : a t=(γ : SL(2, ℝ))^n • a s := by
    simpa only [hn, Subgroup.coe_zpow] using hb.symm
  rw [zpow_smul_axis _ _ _ htrans] at he'
  have hparam := ha.injective he'
  have hnlt : (n : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hP).mp
    nlinarith only [hparam, hs.1, ht.2]
  have hngt : (-1 : ℝ) < (n : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hP).mp
    nlinarith only [hparam, hs.2, ht.1]
  have hn0 : n=0 := by
    have h₁ : n < 1 := by exact_mod_cast hnlt
    have h₂ : -1 < n := by exact_mod_cast hngt
    omega
  simpa only [hn0, Int.cast_zero, zero_mul, add_zero] using hparam.symm

/-- Every original raw PrimitiveAxis of length below the original half-unit
threshold projects injectively on one primitive period. -/
theorem raw_short_axis_injOn (u : PrimitiveAxis (DeckGroup Γ) univ) (hu : u.period < 1/2) :
    Set.InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck=deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have htrans (t : ℝ) : (γ : SL(2, ℝ)) • u.axis t=u.axis (t+u.period) := by
    have h := u.translates t
    rwa [hdeck, deckEquiv_apply] at h
  have hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ := by
    intro η m hm he
    apply u.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hdeck]
  exact short_axis_injOn Γ γ u.axis u.isometry u.period u.period_pos hu htrans hp

/-- The literal original primitive geodesic loop is simple whenever its
actual primitive period is below `1/2`. -/
theorem raw_short_primitiveLoop_simple (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : u.period < 1/2) : (FreeLoops.primitiveLoop Γ u).Simple := by
  intro s hs t ht he
  have hP := u.period_pos
  have hs' : (s : ℝ)*u.period ∈ Ico 0 u.period :=
    ⟨mul_nonneg hs.1 hP.le, by simpa only [one_mul] using (mul_lt_mul_of_pos_right (show (s : ℝ) < 1 from hs.2) hP)⟩
  have ht' : (t : ℝ)*u.period ∈ Ico 0 u.period :=
    ⟨mul_nonneg ht.1 hP.le, by simpa only [one_mul] using (mul_lt_mul_of_pos_right (show (t : ℝ) < 1 from ht.2) hP)⟩
  have he' := raw_short_axis_injOn Γ u hu hs' ht' he
  exact Subtype.ext (mul_right_cancel₀ hP.ne' he')

/-- The same statement at the exact original packing threshold. -/
theorem raw_short_primitiveLoop_simple_original (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : u.period < 2*epsilon) : (FreeLoops.primitiveLoop Γ u).Simple := by
  apply raw_short_primitiveLoop_simple Γ u
  simpa only [epsilon, show (2:ℝ)*(1/4)=1/2 by norm_num] using hu

end WP.Geometry.HyperbolicThin
