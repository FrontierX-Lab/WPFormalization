import Papers.WP.Proof.Geometry.HyperbolicPositiveLength

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots

open Classification Uniqueness Periods AxisClassification

/-- Negative as well as positive powers have their actual signed shift on
the same real axis. -/
theorem zpow_smul_axis (g : SL(2, ℝ)) (a : ℝ → ℍ) (P : ℝ)
    (htrans : ∀ t, g • a t = a (t + P)) (n : ℤ) (t : ℝ) :
    g ^ n • a t = a (t + n * P) := by
  have hinv (t : ℝ) : g⁻¹ • a t = a (t + -P) := by
    apply (isometry_smul ℍ g).injective
    dsimp only
    rw [smul_inv_smul, htrans]
    congr 1
    ring
  cases n with
  | ofNat n => simpa using pow_smul_axis g a P htrans n t
  | negSucc n =>
    have h := pow_smul_axis g⁻¹ a (-P) hinv (n + 1) t
    simpa only [zpow_negSucc, inv_pow, Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
      neg_mul, mul_neg] using h

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- Deck transformations inducing translations on the same actual line
commute, by faithfulness of the original free action at one point. -/
theorem commute_of_axis_shifts (a : ℝ → ℍ) (g h : Γ) (P Q : ℝ)
    (hg : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P))
    (hh : ∀ t, (h : SL(2, ℝ)) • a t = a (t + Q)) : Commute g h := by
  change g * h = h * g
  apply IsCancelSMul.right_cancel _ _ (a 0)
  change ((g : SL(2, ℝ)) * (h : SL(2, ℝ))) • a 0 =
    ((h : SL(2, ℝ)) * (g : SL(2, ℝ))) • a 0
  rw [mul_smul, mul_smul, hh, hg, hg, hh]
  congr 1
  ring

omit [IsCancelSMul Γ ℍ] in
/-- A deck element commuting with a positive translation preserves its
actual axis by a signed parameter shift, using actual axis uniqueness. -/
theorem exists_shift_of_commute (g h : Γ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (hg : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P))
    (hcomm : Commute h g) : ∃ s : ℝ, ∀ t, (h : SL(2, ℝ)) • a t = a (t + s) := by
  have hc : (g : SL(2, ℝ)) * (h : SL(2, ℝ)) =
      (h : SL(2, ℝ)) * (g : SL(2, ℝ)) := congrArg Subtype.val hcomm.eq.symm
  have hb : Isometry (fun t => (h : SL(2, ℝ)) • a t) := (isometry_smul ℍ _).comp ha
  have hgb (t : ℝ) : (g : SL(2, ℝ)) • ((h : SL(2, ℝ)) • a t) =
      (h : SL(2, ℝ)) • a (t + P) := by
    rw [← mul_smul, hc, mul_smul, hg]
  exact FreeLoops.axes_eq_shift g a _ ha hb P P hP hP hg hgb

omit [IsCancelSMul Γ ℍ] in
/-- The least positive actual deck shift is primitive in the original group:
any proper root would commute and produce a strictly smaller positive shift. -/
theorem primitive_of_least_shift (a : ℝ → ℍ) (ha : Isometry a) (δ : Γ) (q : ℝ)
    (hq : IsLeast {r : ℝ | r ∈ shifts Γ a ∧ 0 < r} q)
    (hδ : ∀ t, (δ : SL(2, ℝ)) • a t = a (t + q)) :
    ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ := by
  intro η m hm hroot
  have hcomm : Commute η δ := by
    rw [← hroot]
    exact Commute.self_pow η m
  obtain ⟨s, hs⟩ := exists_shift_of_commute Γ δ η a ha q hq.1.2 hδ hcomm
  have hms : (m : ℝ) * s = q := by
    have hrootSL : (η : SL(2, ℝ)) ^ m = (δ : SL(2, ℝ)) := congrArg Subtype.val hroot
    have he := pow_smul_axis (η : SL(2, ℝ)) a s hs m 0
    rw [hrootSL, hδ] at he
    simpa only [zero_add] using (ha.injective he).symm
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hspos : 0 < s := by nlinarith only [hmreal, hms, hq.1.2]
  have hqs : q ≤ s := hq.2 ⟨⟨η, hs⟩, hspos⟩
  nlinarith only [hms, hq.1.2, hqs, mul_le_mul_of_nonneg_right hmreal hspos.le]

variable [DiscreteTopology Γ]

/-- Every actual hyperbolic element is a positive power of a constructed
primitive hyperbolic deck translation, obtained from the true period subgroup. -/
theorem exists_primitive_root (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    ∃ δ : Γ, ∃ m : ℕ, 0 < m ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      2 < |Matrix.trace (δ : SL(2, ℝ)).val| ∧ γ = δ ^ m ∧
      translationLength γ = m * translationLength δ := by
  let a := hyperbolicAxis γ hγ
  have ha : Isometry a := isometry_hyperbolicAxis γ hγ
  have htrans := hyperbolicAxis_translates γ hγ
  have hpos := Classification.translationLength_pos γ hγ
  have hshift : translationLength γ ∈ shifts Γ a := ⟨γ, htrans⟩
  obtain ⟨q, hq, hgen⟩ := exists_positive_generator Γ a ha _ hpos hshift
  obtain ⟨δ, hδ⟩ := hq.1.1
  have hδprim := primitive_of_least_shift Γ a ha δ q hq hδ
  have hδhyper := hyperbolic_of_positive_axis δ a ha q hq.1.2 hδ
  have hδlen := period_eq_translationLength δ a ha q hq.1.2 hδ
  rw [hgen, AddSubgroup.mem_zmultiples_iff] at hshift
  obtain ⟨m, hm⟩ := hshift
  have hmreal : (m : ℝ) * q = translationLength γ := by simpa only [zsmul_eq_mul] using hm
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := by nlinarith only [hmreal, hq.1.2, hpos]
    exact_mod_cast this
  lift m to ℕ using hmpos.le
  have hroot : δ ^ m = γ := by
    apply IsCancelSMul.right_cancel _ _ (a 0)
    change ((δ : SL(2, ℝ)) ^ m) • a 0 = (γ : SL(2, ℝ)) • a 0
    rw [pow_smul_axis δ a q hδ, htrans]
    congr 1
    simpa using hmreal
  refine ⟨δ, m, by exact_mod_cast hmpos, hδprim, hδhyper, hroot.symm, ?_⟩
  rw [← hδlen]
  exact hmreal.symm

/-- The actual centralizer of a positive power of a primitive hyperbolic
translation is exactly its integer powers. -/
theorem commute_iff_zpow_of_primitive_root (γ δ : Γ)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hprimitive : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ)
    (m : ℕ) (hm : 0 < m) (hroot : γ = δ ^ m) (η : Γ) :
    Commute η γ ↔ ∃ n : ℤ, η = δ ^ n := by
  let a := hyperbolicAxis δ hδ
  let Q := translationLength δ
  have ha : Isometry a := isometry_hyperbolicAxis δ hδ
  have hQ : 0 < Q := Classification.translationLength_pos δ hδ
  have htrans : ∀ t, (δ : SL(2, ℝ)) • a t = a (t + Q) := hyperbolicAxis_translates δ hδ
  have hγtrans (t : ℝ) : (γ : SL(2, ℝ)) • a t = a (t + m * Q) := by
    rw [hroot]
    exact pow_smul_axis δ a Q htrans m t
  have hmQ : 0 < (m : ℝ) * Q := mul_pos (by exact_mod_cast hm) hQ
  constructor
  · intro hc
    obtain ⟨s, hs⟩ := exists_shift_of_commute Γ γ η a ha (m * Q) hmQ hγtrans hc
    let u := PrimitiveAxisBridge.primitiveAxis Γ δ hδ hprimitive
    have hp : Function.Periodic (OrbitSurface.projection Γ ∘ u.axis) s :=
      projected_periodic_of_mem_shifts Γ a (show s ∈ shifts Γ a from ⟨η, hs⟩)
    obtain ⟨n, hn⟩ := (PrimitiveAxisBridge.primitiveAxis_periodic_iff Γ u s).mp hp
    refine ⟨n, ?_⟩
    apply IsCancelSMul.right_cancel _ _ (a 0)
    change (η : SL(2, ℝ)) • a 0 = ((δ : SL(2, ℝ)) ^ n) • a 0
    rw [hs, zpow_smul_axis δ a Q htrans]
    congr 1
    simpa only [zero_add, u, PrimitiveAxisBridge.primitiveAxis, Q] using hn
  · rintro ⟨n, rfl⟩
    exact commute_of_axis_shifts Γ a (δ ^ n) γ (n * Q) (m * Q)
      (zpow_smul_axis δ a Q htrans n) hγtrans

/-- Actual primitive-root decomposition together with the complete cyclic
centralizer, ready for constructing the corresponding cyclic cover. -/
theorem exists_primitive_root_with_centralizer (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    ∃ δ : Γ, ∃ m : ℕ, 0 < m ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      2 < |Matrix.trace (δ : SL(2, ℝ)).val| ∧ γ = δ ^ m ∧
      translationLength γ = m * translationLength δ ∧
      (∀ η : Γ, Commute η γ ↔ ∃ n : ℤ, η = δ ^ n) := by
  obtain ⟨δ, m, hm, hprim, hδ, heq, hlen⟩ := exists_primitive_root Γ γ hγ
  exact ⟨δ, m, hm, hprim, hδ, heq, hlen,
    commute_iff_zpow_of_primitive_root Γ γ δ hδ hprim m hm heq⟩

end WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
