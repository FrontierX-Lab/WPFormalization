import Papers.WP.Proof.Tight.JointPantsCollapse
import Papers.WP.Proof.Tight.JointCuspTrace
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy
import Papers.WP.Proof.Geometry.ParabolicNormalizer
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMixedPeripheralLength
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths
/-! At a specified cusp, at most one short pair of pants with an external
boundary contributes. This is a uniqueness statement on marked words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspUnique

open Set Function
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicThin
open WP.V5.Local.BorderedWP.TraceCoordinates (parabolic_abs_trace peripheral_abs_trace
  sl_mk_eq_sign projective_class_neg_eq abs_trace_eq_of_projective_eq)
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.WeilPetersson WP.V5.Local.CoreSL
open PantsCollapse

variable {Γ : SurfaceGroup} {n : ℕ} {a b x y t : Deck Γ}

lemma joint_trans {u v w : Deck Γ} (h : pslConjugateOrInverse u v)
    (h' : pslConjugateOrInverse v w) : pslConjugateOrInverse u w :=
  pslConjugateOrInverse_equivalence.trans h h'

lemma symm {u v : Deck Γ} (h : pslConjugateOrInverse u v) : pslConjugateOrInverse v u :=
  pslConjugateOrInverse_equivalence.symm h

lemma conj (x b : Deck Γ) : pslConjugateOrInverse x (b * x * b⁻¹) :=
  ⟨b, Or.inl rfl⟩

lemma inverse (x : Deck Γ) : pslConjugateOrInverse x x⁻¹ :=
  ⟨1, Or.inr (by group)⟩

lemma choose_end {c : Deck Γ} (h : PantsWords a b c) (ht : pslConjugateOrInverse b t) :
    ∃ v : Deck Γ, pslConjugateOrInverse a v ∧ pslConjugateOrInverse c (v * t) := by
  obtain ⟨u, r, w, hmul, hu, hr, hw⟩ := h
  have hc : pslConjugateOrInverse c (u * r) := by
    rw [eq_inv_of_mul_eq_one_left hmul]
    exact joint_trans hw (inverse w)
  obtain ⟨d, hd|hd⟩ := joint_trans (symm hr) ht
  · refine ⟨d * u * d⁻¹, joint_trans hu (conj _ _), ?_⟩
    rw [hd, show d * u * d⁻¹ * (d * r * d⁻¹) = d * (u * r) * d⁻¹ by group]
    exact joint_trans hc (conj _ _)
  refine ⟨d * u⁻¹ * d⁻¹, joint_trans (joint_trans hu (inverse _)) (conj _ _), ?_⟩
  rw [hd]
  exact joint_trans hc ⟨d * r, Or.inr (by group)⟩

lemma primitive_conj (h : IsPrimitiveDeck Γ a) (d : Deck Γ) :
    IsPrimitiveDeck Γ (d * a * d⁻¹) := by
  refine ⟨?_, primitive_conjugate d a h.2⟩
  exact (map_ne_one_iff (MulAut.conj d) (MulAut.conj d).injective).mpr h.1

lemma primitive_of_label (P : PeripheralSystem Γ n) (i : Fin n)
    (hx : pslConjugateOrInverse (P.generator i) x) : IsPrimitiveDeck Γ x := by
  obtain ⟨d, hd|hd⟩ := hx
  · rw [hd]
    exact primitive_conj (P.primitive i) d
  rw [hd]
  exact primitive_conj ⟨inv_ne_one.mpr (P.primitive i).1,
    primitive_inverse _ (P.primitive i).2⟩ d

lemma lift_primitive {G H : Type*} [Group G] [Group H] (f : G ≃* H)
    (a : G) (h : ∀ b : G, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a) (b : H) (m : ℕ) (hm : 2 ≤ m) :
    b ^ m ≠ f a := by
  intro he
  apply h (f.symm b) m hm
  apply f.injective
  rwa [map_pow, f.apply_symm_apply]

lemma lift_reference_trace (l : SL2Lift (Deck Γ)) (x : Deck Γ) :
    |Matrix.trace (l.equivalence.symm x).val.val| = originalAbsoluteTrace (x : PSL2) := by
  rw [← originalAbsoluteTrace_project]
  change originalAbsoluteTrace (QuotientGroup.mk (l.equivalence.symm x).val) = _
  rw [l.projects, l.equivalence.apply_symm_apply]

lemma commuting_peripheral (P : PeripheralSystem Γ n) (i : Fin n)
    (hx : pslConjugateOrInverse (P.generator i) x)
    (hy : IsPrimitiveDeck Γ y) (hc : Commute x y) : y = x ∨ y = x⁻¹ := by
  let l := classicalLift (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let f := l.equivalence.symm
  have ht := lift_reference_trace l x
  rw [original_abs_trace_of_signed_conjugate hx,
    original_abs_trace_two_of_parabolic (P.parabolic i)] at ht
  have hp := primitive_of_label P i hx
  have he := primitive_parabolic_eq_or_inv_of_commute l.group (f x) (f y)
    ((map_ne_one_iff f f.injective).mpr hp.1) ht (lift_primitive f x hp.2)
    ((map_ne_one_iff f f.injective).mpr hy.1) (lift_primitive f y hy.2) (hc.map f)
  rcases he with h|h
  · exact Or.inl (f.injective h)
  exact Or.inr (f.injective (by rw [map_inv, h]))

lemma no_axial (P : PeripheralSystem Γ n) (i : Fin n)
    (hx : pslConjugateOrInverse (P.generator i) x) (hy : pslConjugateOrInverse a y)
    (ha : IsAxial (a : PSL2)) (hc : Commute x y) : False := by
  let l := classicalLift (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let f := l.equivalence.symm
  have ht := lift_reference_trace l x
  rw [original_abs_trace_of_signed_conjugate hx,
    original_abs_trace_two_of_parabolic (P.parabolic i)] at ht
  have hu := lift_reference_trace l y
  rw [original_abs_trace_of_signed_conjugate hy] at hu
  apply not_commute_conjugate_parabolic_hyperbolic l.group (f y) (f x)
    ((original_abs_trace_gt_two_of_axial ha).trans_eq hu.symm) ht
    ((map_ne_one_iff f f.injective).mpr (primitive_of_label P i hx).1)
  rw [(hc.map f).symm.eq, mul_inv_cancel_right]

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))

local notation "δ" => mixedFrickeNativeDeckEquiv ρ l

lemma projects (x : Deck R.val) :
    (QuotientGroup.mk (δ x).val : PSL2) = ρ.val.hom x := by
  rw [l.projects]
  exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict x))

lemma choose_cusp (k : Fin n) (hk : L k = 0) :
    ∃ t : Deck R.val, pslConjugateOrInverse (P.generator k) t ∧
      ∃ K : SL(2, ℝ), same (K⁻¹ * (δ t).val * K) (unipotent (-1)) := by
  let Γ := BorderedWP.markedImage ρ
  let _ : DiscreteTopology (Deck Γ) := Γ.property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let a := P.generator k
  have hpa : IsParabolicPSL (ρ.val.hom a) :=
    (ρ.property.cusps a).mpr ⟨k, 1, 1, hk, one_ne_zero, by simp [a]⟩
  have hm : δ a ∈ primitiveParabolics l.group := by
    refine ⟨(map_ne_one_iff δ (δ).injective).mpr (P.primitive k).1, ?_,
      lift_primitive δ _ (P.primitive k).2⟩
    exact parabolic_abs_trace (δ a).val ((projects ρ l a).symm ▸ hpa)
  let c := (⟨δ a, hm⟩ : ↥(primitiveParabolics l.group))
  obtain ⟨g, K, he, ht⟩ := exists_unit_cusp_class_frame l.group
    (Quotient.mk (parabolicCuspSetoid l.group) c)
  obtain ⟨b, hb⟩ := (parabolicCuspClass_eq_iff l.group c g).mp he.symm
  refine ⟨((δ).symm g.val)⁻¹, ?_, K, ?_⟩
  · refine joint_trans ?_ (inverse ((δ).symm g.val))
    refine ⟨(δ).symm b, ?_⟩
    change g.val = b * δ a * b⁻¹ ∨ g.val = b * (δ a)⁻¹ * b⁻¹ at hb
    rcases hb with h|h
    · left
      rw [h, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]
    right
    rw [h, map_mul, map_mul, map_inv, map_inv, MulEquiv.symm_apply_apply]
  · have hu : (unipotent 1)⁻¹ = unipotent (-1) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [unipotent, Matrix.adjugate_fin_two]
    have hi := (show same (K⁻¹ * g.val.val * K) (unipotent 1) from ht).inv
    rw [hu] at hi
    rw [map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_inv]
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hi

lemma abs_trace (x : Deck R.val) (ha : IsAxial (ρ.val.hom x)) :
    |Matrix.trace (δ x).val.val| =
      2 * Real.cosh (physicalLength (ρ.val.hom x) / 2) := by
  have hax : IsAxial (QuotientGroup.mk (δ x).val) := (projects ρ l x).symm ▸ ha
  have ht := Classification.abs_trace_eq_cosh_translationLength _
    ((isAxial_mk_iff (δ x).val).mp hax)
  rw [← projects ρ l x]
  exact ht

lemma image_axial (x : Deck R.val) (hx : IsAxial (x : PSL2)) : IsAxial (ρ.val.hom x) := by
  have hne : ρ.val.hom x ≠ 1 := by
    intro h
    exact axial_ne_one hx (congrArg Subtype.val (ρ.property.faithful (h.trans
      ρ.val.hom.map_one.symm)))
  by_contra h
  have hp := (WP.V5.Local.ConformalWitness.ScreenedFiniteCap.parabolic_iff_not_axial_of_deck
    (BorderedWP.markedImage ρ) _ (show ρ.val.hom x ∈ ρ.val.hom.range from ⟨x, rfl⟩) hne).mpr h
  obtain ⟨i, b, m, _, hm, he⟩ := (ρ.property.cusps x).mp hp
  exact parabolic_not_axial ((P.complete x).mpr ⟨i, b, m, hm, he⟩) hx

lemma le_trace (k : Fin n) (x y : Deck R.val) (hx : IsAxial (x : PSL2))
    (hy : pslConjugateOrInverse x y) (h : physicalLength (ρ.val.hom x) ≤ L k) :
    |Matrix.trace (δ y).val.val| ≤ 2 * Real.cosh (L k / 2) := by
  have he : physicalLength (ρ.val.hom y) = physicalLength (ρ.val.hom x) :=
    congrArg (referenceWordLength ρ) (Quot.sound hy).symm
  have ha : IsAxial (y : PSL2) := by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (y : PSL2)
    have ht := original_abs_trace_gt_two_of_axial hx
    rw [← original_abs_trace_of_signed_conjugate hy, ← hA, originalAbsoluteTrace_project] at ht
    rw [← hA]
    exact (isAxial_mk_iff A).mpr ht
  have hn : 0 ≤ physicalLength (ρ.val.hom x) := le_csInf (range_nonempty _) (by
    rintro _ ⟨z, rfl⟩
    exact dist_nonneg)
  rw [abs_trace ρ l y (image_axial ρ y ha), he]
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (by norm_num)
  rwa [abs_of_nonneg (by positivity : 0 ≤ physicalLength (ρ.val.hom x) / 2),
    abs_of_nonneg (by linarith : 0 ≤ L k / 2), div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]

open CuspTrace

def proj : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

lemma proj_neg (A : SL(2, ℝ)) : proj (-A) = proj A := projective_class_neg_eq A

def hol (K : SL(2, ℝ)) : Deck R.val →* PSL2 :=
  (MulAut.conj (proj K)⁻¹).toMonoidHom.comp ρ.val.hom

theorem hol_injective (K : SL(2, ℝ)) : Injective (hol ρ K) :=
  (MulAut.conj (proj K)⁻¹).injective.comp ρ.property.faithful

theorem hol_project (K : SL(2, ℝ)) (x : Deck R.val) :
    proj (inWall K (δ x).val) = hol ρ K x := by
  have he : proj (δ x).val = ρ.val.hom x := projects ρ l x
  simp [hol, inWall, he]

lemma get_cusp (k : Fin n) (hk : L k = 0) :
    ∃ t : Deck R.val, pslConjugateOrInverse (P.generator k) t ∧ ∃ K : SL(2, ℝ),
      proj cusp = hol ρ K t ∧ Nonelliptic (changeFrame (signed l.group) K) := by
  obtain ⟨t, ht, K, hh⟩ := choose_cusp ρ l k hk
  let Γ := BorderedWP.markedImage ρ
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  refine ⟨t, ht, K, ?_, frame_nonelliptic _ K (abs_trace_ge_two_of_mem l.group) ?_⟩
  · rw [← hol_project ρ l K t]
    change same (inWall K (δ t).val) cusp at hh
    rcases hh with h|h
    · rw [h]
    rw [h, proj_neg]
  change same (inWall K (δ t).val) cusp at hh
  rcases hh with h|h
  · rw [← h]
    exact frame_mem _ _ K (mem_signed _ _ (δ t).property)
  rw [show cusp = -inWall K (δ t).val by rw [h, neg_neg], ← show
    inWall K (-(δ t).val) = -inWall K (δ t).val by simp [inWall]]
  exact frame_mem _ _ K (neg_mem_signed _ _ (δ t).property)

lemma peripheral_wall (i : Fin n) (hi : 0 < L i) (x : Deck R.val)
    (hx : pslConjugateOrInverse (P.generator i) x) : Wall (δ x).val (signed l.group) := by
  have h := native_boundary ρ l i hi
  obtain ⟨d, hd|hd⟩ := hx
  · rw [hd, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    simpa only [inv_inv] using move_wall _ _ _ h (mem_signed _ _ (l.group.inv_mem (δ d).property))
  rw [hd, map_mul, map_mul, map_inv, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_inv]
  simpa only [inv_inv] using move_wall _ _ _ (inv_wall _ _ h)
    (mem_signed _ _ (l.group.inv_mem (δ d).property))

lemma peripheral_gt (i : Fin n) (hi : 0 < L i) (x : Deck R.val)
    (hx : pslConjugateOrInverse (P.generator i) x) : 2 < |tr (δ x).val| := by
  have ht := original_abs_trace_gt_two_of_axial (ρ.property.boundary_axial i hi)
  rw [← projects ρ l (P.generator i), originalAbsoluteTrace_project] at ht
  have he := peripheral_abs_trace ρ i x hx _ (projects ρ l x)
  have hu := peripheral_abs_trace ρ i (P.generator i) ⟨1, Or.inl (by group)⟩ _
    (projects ρ l (P.generator i))
  exact ht.trans_eq (hu.trans he.symm)

lemma short_lift (i : Fin n) (hi : 0 < L i)
    (x t a : Deck R.val) (hx : pslConjugateOrInverse (P.generator i) x)
    (ha : IsAxial (a : PSL2)) (hy : pslConjugateOrInverse a (x * t))
    (hl : physicalLength (ρ.val.hom a) ≤ L i)
    (K : SL(2, ℝ)) (ht : proj cusp = hol ρ K t)
    (hg : Nonelliptic (changeFrame (signed l.group) K)) :
    ∃ A : SL(2, ℝ), proj A = hol ρ K x ∧ A ∈ changeFrame (signed l.group) K ∧
      Wall A (changeFrame (signed l.group) K) ∧ Short A := by
  let G := changeFrame (signed l.group) K
  let D := inWall K (δ x).val
  have hp : proj D = hol ρ K x := hol_project ρ l K x
  have hw : Wall D G := frame_wall _ _ K (peripheral_wall ρ l i hi x hx)
  have hd : 2 < |tr D| := by
    rw [show tr D = tr (δ x).val from trace_inWall _ K]
    exact peripheral_gt ρ l i hi x hx
  have hv : ∃ A : SL(2, ℝ), proj A = hol ρ K x ∧ A ∈ G ∧ Wall A G ∧
      2 < tr A ∧ tr A = |tr D| := by
    rcases le_total 0 (tr D) with h|h
    · rw [abs_of_nonneg h] at hd
      exact ⟨D, hp, frame_mem _ _ K (mem_signed _ _ (δ x).property), hw, hd,
        (abs_of_nonneg h).symm⟩
    have hn : tr (-D) = |tr D| := by simp [tr, abs_of_nonpos h]
    have hm : -D ∈ G := by
      rw [show -D = inWall K (-(δ x).val) by simp [D, inWall]]
      exact frame_mem _ _ K (neg_mem_signed _ _ (δ x).property)
    exact ⟨-D, (proj_neg D).trans hp, hm, neg_wall _ _ hw, hd.trans_eq hn.symm, hn⟩
  obtain ⟨A, he, hm, hw', hh, hn⟩ := hv
  refine ⟨A, he, hm, hw', short_of_trace _ _ hg hw' hm hh ?_⟩
  have hq : proj (A * cusp) = proj (inWall K (δ (x * t)).val) := by
    rw [map_mul, he, ht, hol_project, map_mul]
  have heq : |tr (A * cusp)| = |tr (inWall K (δ (x * t)).val)| :=
    abs_trace_eq_of_projective_eq _ _ hq
  rw [heq, trace_inWall, hn, show tr D = tr (δ x).val from trace_inWall _ K]
  exact (le_trace ρ l i a (x * t) ha hy hl).trans_eq
    (peripheral_abs_trace ρ i x hx _ (projects ρ l x)).symm

lemma short_inv (A B : SL(2, ℝ)) (ha : Short A) (hb : Short B) :
    proj B ≠ proj A⁻¹ := by
  intro h
  rcases sl_mk_eq_sign B A⁻¹ h with e|e
  · have hn := hb.1
    rw [e, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hn
    change 0 < - A 1 0 at hn
    linarith [ha.1]
  have hn := hb.2.1
  rw [e, tr, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, Uniqueness.trace_inv] at hn
  have hp := ha.2.1
  unfold tr at hp
  linarith

lemma shift_proj (H : Deck Γ →* PSL2) (T : proj cusp = H t) (v : Deck Γ) (B : SL(2, ℝ))
    (hB : proj B = H v) (m : ℤ) :
    proj (shift B m) = H (t ^ m * v * (t ^ m)⁻¹) := by
  simp only [shift, map_mul, map_zpow, map_inv, T, hB]

lemma partner_proj (H : Deck Γ →* PSL2) (T : proj cusp = H t) (v : Deck Γ) (B : SL(2, ℝ))
    (hB : proj B = H v) : proj (partner B) = H (v * t)⁻¹ := by
  rw [partner, proj_neg, map_inv, map_mul, map_inv, map_mul, T, hB]

theorem ordered_unique (P : PeripheralSystem Γ n) (i j : Fin n)
    (H : Deck Γ →* PSL2) (hf : Injective H) (T : proj cusp = H t)
    (hx : pslConjugateOrInverse (P.generator i) x)
    (hy : pslConjugateOrInverse (P.generator j) y)
    (hu : pslConjugateOrInverse a (x * t)) (hv : pslConjugateOrInverse b (y * t))
    (hb : IsAxial (b : PSL2)) (G : Subgroup SL(2, ℝ)) (hg : Nonelliptic G)
    (A B : SL(2, ℝ)) (ha' : proj A = H x) (hb' : proj B = H y)
    (hA : A ∈ G) (hB : B ∈ G) (hw : Wall A G) (hw' : Wall B G)
    (hs : Short A) (hs' : Short B) (ho : tr B ≤ tr A) :
    i = j ∧ pslConjugateOrInverse a b := by
  rcases alternatives A B G hg hA hB hw hw' hs hs' ho with ⟨m, h⟩|⟨m, h⟩
  · have hm := h.map proj
    rw [ha', shift_proj H T y B hb' m] at hm
    have he := Commute.of_map hf hm
    have hy' := joint_trans hy (conj y (t ^ m))
    rcases commuting_peripheral P i hx (primitive_of_label P j hy') he with h'|h'
    · have hj : i = j := by
        by_contra hne
        rw [h'] at hy'
        exact P.distinct i j hne (joint_trans hx (symm hy'))
      refine ⟨hj, joint_trans hu (symm (joint_trans hv ?_))⟩
      rw [← h']
      refine ⟨t ^ m, Or.inl ?_⟩
      group
    exact (short_inv A (shift B m) hs (shift_short B m hs') (by
      rw [shift_proj H T y B hb' m, h', map_inv, map_inv, ha'])).elim
  have hm := h.map proj
  rw [ha', shift_proj H T _ _ (partner_proj H T y B hb') m] at hm
  have he := Commute.of_map hf hm
  have hw'' := joint_trans (joint_trans hv (inverse (y * t))) (conj _ (t ^ m))
  exact (no_axial P i hx hw'' hb he).elim

/-- In a mixed marked representation, two short pants decompositions based at
a single cusp identify the same labelled boundary and the same third cuff.
The threshold is closed, so equality does not require an exceptional set. -/
theorem unique_cuff (i j k : Fin n) (hi : 0 < L i) (hj : 0 < L j) (hk : L k = 0)
    (a b : Deck R.val) (ha : IsAxial (a : PSL2)) (hb : IsAxial (b : PSL2))
    (ha' : PantsWords (P.generator i) (P.generator k) a)
    (hb' : PantsWords (P.generator j) (P.generator k) b)
    (hla : physicalLength (ρ.val.hom a) ≤ L i) (hlb : physicalLength (ρ.val.hom b) ≤ L j) :
    i = j ∧ pslConjugateOrInverse a b := by
  let l₀ := classicalLift (Deck (BorderedWP.markedImage ρ))
    (BorderedWP.markedImage ρ).property.2
  obtain ⟨t, ht, K, he, hg⟩ := get_cusp ρ l₀ k hk
  obtain ⟨x, hx, hu⟩ := choose_end ha' ht
  obtain ⟨y, hy, hv⟩ := choose_end hb' ht
  obtain ⟨A, ha₁, ha₂, ha₃, ha₄⟩ := short_lift ρ l₀ i hi x t a hx ha hu hla K he hg
  obtain ⟨B, hb₁, hb₂, hb₃, hb₄⟩ := short_lift ρ l₀ j hj y t b hy hb hv hlb K he hg
  rcases le_total (tr B) (tr A) with ho|ho
  · exact ordered_unique P i j _ (hol_injective ρ K) he hx hy hu hv hb _ hg A B
      ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ ha₄ hb₄ ho
  have hh := ordered_unique P j i _ (hol_injective ρ K) he hy hx hv hu ha _ hg B A
    hb₁ ha₁ hb₂ ha₂ hb₃ ha₃ hb₄ ha₄ ho
  exact ⟨hh.1.symm, symm hh.2⟩

/-- A geometric marking moves a representative to an actual simple axial word.
Recording only its unoriented class is enough for comparing two short cuffs. -/
def qualifies (i k : Fin n) (w : ReferenceUnorientedWord R) : Prop :=
  ∃ a : Deck R.val, referenceUnorientedWord a = w ∧ IsAxial (a : PSL2) ∧
    PantsWords (P.generator i) (P.generator k) a ∧ physicalLength (ρ.val.hom a) ≤ L i

lemma positive (i k : Fin n) (w : ReferenceUnorientedWord R) (h : qualifies ρ i k w) :
    0 < L i := by
  obtain ⟨a, _, ha, _, hl⟩ := h
  let l₀ := classicalLift (Deck (BorderedWP.markedImage ρ))
    (BorderedWP.markedImage ρ).property.2
  have ht := le_trace ρ l₀ i a a ha (pslConjugateOrInverse_equivalence.refl a) hl
  refine lt_of_le_of_ne (ρ.property.nonnegative i) ?_
  intro h
  have hp := original_abs_trace_gt_two_of_axial (image_axial ρ a ha)
  rw [← projects ρ l₀ a, originalAbsoluteTrace_project] at hp
  rw [← h, zero_div, Real.cosh_zero, mul_one] at ht
  exact (not_le_of_gt hp) ht

lemma unique_word {i j k : Fin n} (hk : L k = 0) {u v : ReferenceUnorientedWord R}
    (hu : qualifies ρ i k u) (hv : qualifies ρ j k v) : i = j ∧ u = v := by
  have hi := positive ρ i k u hu
  have hj := positive ρ j k v hv
  obtain ⟨a, rfl, ha, ha', hla⟩ := hu
  obtain ⟨b, rfl, hb, hb', hlb⟩ := hv
  obtain ⟨he, hr⟩ := unique_cuff ρ i j k hi hj hk a b ha hb ha' hb' hla hlb
  exact ⟨he, Quot.sound hr⟩

open WP.V5.Local.WPSource
open scoped ENNReal

lemma zero_or_one {p : ℕ} (e : Fin p → Fin n) (he : Injective e)
    (k : Fin n) (hk : L k = 0) (f : Fin p → ℝ≥0∞) (S : Fin p → Set (ReferenceUnorientedWord R))
    (hf : ∀ i, f i = ∑' w : ↥(S i), (Iic (L (e i))).indicator (fun _ => (1 : ℝ≥0∞))
      (referenceWordLength ρ w.val))
    (hq : ∀ i, ∀ w : ↥(S i), referenceWordLength ρ w.val ≤ L (e i) →
      qualifies ρ (e i) k w.val) : (∑ i, f i) = 0 ∨ (∑ i, f i) = 1 := by
  by_cases h : ∃ i, ∃ w : ↥(S i), referenceWordLength ρ w.val ≤ L (e i)
  · obtain ⟨i, w, hw⟩ := h
    have hu := hq i w hw
    right
    rw [Finset.sum_eq_single i]
    · rw [hf, tsum_eq_single w]
      · exact indicator_of_mem (hw : referenceWordLength ρ w.val ∈ Iic (L (e i)))
          (fun _ => (1 : ℝ≥0∞))
      intro v hv
      apply indicator_of_notMem
      intro hh
      exact hv (Subtype.ext (unique_word ρ hk (hq i v hh) hu).2)
    · intro j _ hne
      rw [hf, ENNReal.tsum_eq_zero]
      intro v
      apply indicator_of_notMem
      intro hh
      exact hne (he (unique_word ρ hk (hq j v hh) hu).1)
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  left
  apply Finset.sum_eq_zero
  intro i _
  rw [hf, ENNReal.tsum_eq_zero]
  intro w
  apply indicator_of_notMem
  exact fun hh => h ⟨i, w, hh⟩

theorem marked_sum {p : ℕ} {P : PeripheralSystem R.val (p + 1)}
    (M : GeometricMarkingGroup P) (L : Fin p → ℝ)
    (X : BorderedWP.Moduli P (Fin.append L (fun _ : Fin 1 => 0)))
    (f : Fin p → ℝ≥0∞)
    (hf : ∀ i : Fin p, ∃ a : PSLAxis R.val,
      PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) a.deck ∧
      f i = referenceOrbitLengthTest M a.deck (CuspOrbit.test i L) X) :
    (∑ i, f i) = 0 ∨ (∑ i, f i) = 1 := by
  obtain ⟨r, hr⟩ := Quot.exists_rep X
  have he : BorderedWP.toModuli r = X := hr
  rw [← he] at hf
  choose a ha htest using hf
  let E := Fin.append L (fun _ : Fin 1 => 0)
  have hl (i : Fin p) : Fin.append L (fun _ : Fin 1 => 0) i.castSucc = L i := by
    exact Fin.append_left L (fun _ : Fin 1 => (0 : ℝ)) i
  have hk : E (Fin.last p) = 0 := by
    exact Fin.append_right L (fun _ : Fin 1 => (0 : ℝ)) 0
  apply zero_or_one r Fin.castSucc (Fin.castSucc_injective p) _ hk f
    (fun i => ReferenceWordOrbit M (a i).deck)
  · intro i
    rw [htest, referenceOrbitLengthTest_toModuli, hl]
    rfl
  intro i w hw
  obtain ⟨u, hu⟩ := w.property
  refine ⟨u.val (a i).deck, hu, geometric_axial P M u (a i),
    transported P i (a i).deck (ha i) M u, ?_⟩
  rw [← hu, referenceWordLength_mk] at hw
  exact hw

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.External WP.V5.Local.BorderedSource CuspOrbit
local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p : ℕ}

/-- Every simultaneous family of the genuine marked orbit tests has total count
zero or one on every individual surface. -/
theorem joint_sum (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞)
    (hf : JointFamily g hs L hL f)
    (X : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0))) :
    (∑ i, f i X) = 0 ∨ (∑ i, f i X) = 1 := by
  obtain ⟨Slices, h⟩ := hf
  let hg := with_cusp_stable g hs
  let S := (W₀).typeData g (p + 1) hg
  let R := S.reference
  let P := S.referencePeripheral
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let A := Fin.append L (fun _ : Fin 1 => 0)
  let e := (Slices.typeSource g (p + 1) hg).toOriginal A (CuspOrbit.extended_nonneg L hL)
  apply marked_sum S.markingGroup L (e.symm X) (fun i => f i X)
  intro i
  obtain ⟨T, j, hc, he⟩ := h i
  refine ⟨T.axis (j 0), orbit_words g i P l T j hc, ?_⟩
  exact congrFun he X

open MeasureTheory

def missed {α : Type*} {p : ℕ} (S : Set α) (f : Fin p → α → ℝ≥0∞) :=
  S ∩ {x | (∑ i, f i x) = 0}

lemma mass_formula {α : Type*} [MeasurableSpace α] {p : ℕ}
    (μ : Measure α) (S : Set α) (f : Fin p → α → ℝ≥0∞) (K : Fin p → ℝ)
    (hs : MeasurableSet S) (hm : ∀ i, Measurable (f i)) (hk : ∀ i, 0 ≤ K i)
    (hi : ∀ i, (∫⁻ x, f i x ∂μ) = ENNReal.ofReal (K i))
    (hz : ∀ x, x ∉ S → ∀ i, f i x = 0)
    (hu : ∀ x, (∑ i, f i x) = 0 ∨ (∑ i, f i x) = 1) :
    μ S = ENNReal.ofReal (∑ i, K i) + μ (missed S f) := by
  have hF : Measurable (fun x => ∑ i, f i x) :=
    Finset.measurable_fun_sum _ (fun i _ => hm i)
  have hh : MeasurableSet (missed S f) := hs.inter (measurableSet_eq_fun hF measurable_const)
  have he : ∀ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x =
      (∑ i, f i x) + (missed S f).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ S
    · rcases hu x with h|h
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ missed S f from ⟨hx, h⟩), h, zero_add]
      · have hn : x ∉ missed S f := fun h' => one_ne_zero (h.symm.trans h'.2)
        rw [indicator_of_mem hx, indicator_of_notMem hn, h, add_zero]
    have hn : x ∉ missed S f := fun h => hx h.1
    rw [indicator_of_notMem hx, indicator_of_notMem hn, add_zero]
    exact (Finset.sum_eq_zero (fun i _ => hz x hx i)).symm
  have h := lintegral_congr (μ := μ) he
  rw [lintegral_indicator hs, setLIntegral_one, lintegral_add_left hF,
    lintegral_indicator hh, setLIntegral_one, lintegral_finsetSum _ (fun i _ => hm i)] at h
  simpa only [hi, ENNReal.ofReal_sum_of_nonneg (fun i _ => hk i)] using h

open WP.TightMoments CuspDefect

/-- Only the WP mass of missed configurations separates the actual defect from
the unfolded integral. There is no multiplicity correction. -/
theorem joint_mass (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let A := Fin.append L (fun _ : Fin 1 => 0)
    let S := obstruction g (p + 1) A p
    let μ := actualWPModuliMeasure g (p + 1) A
    ∃ f : Fin p → actualWPModuli g (p + 1) A → ℝ≥0∞,
      JointFamily g hs L hL f ∧ (∀ i, Measurable (f i)) ∧
      defect g (p + 1) A p = (∑ i, CuspOrbit.kernel g i jointTheory L) +
        (μ (missed S f)).toReal ∧
      (ObstructionIntegral g p 0 L ↔ μ (missed S f) = 0) := by
  obtain ⟨f, hf, hm, hi, hz, _⟩ := joint_supported_orbits g hs L hL
  let A := Fin.append L (fun _ : Fin 1 => 0)
  let S := obstruction g (p + 1) A p
  let μ := actualWPModuliMeasure g (p + 1) A
  let K := fun i => CuspOrbit.kernel g i jointTheory L
  have hk : ∀ i, 0 ≤ K i := fun i => kernel_nonneg g i jointGeometry hs L hL
  have hz' : ∀ X, X ∉ S → ∀ i, f i X = 0 := by
    intro X hX
    unfold S A at hX
    rw [obstruction_eq g L (region_eq hs L 1), mem_compl_iff, not_not] at hX
    exact hz X hX
  have he := mass_formula μ S f K (measurable_obstruction _ _ _ _) hm hk hi hz'
    (joint_sum hs L hL f hf)
  have hn : μ (missed S f) ≠ ∞ :=
    full_finite (with_cusp_stable g hs) (CuspOrbit.extended_nonneg L hL) _
  have hd : defect g (p + 1) A p = (∑ i, K i) + (μ (missed S f)).toReal := by
    change (μ S).toReal = _
    rw [he, ENNReal.toReal_add ENNReal.ofReal_ne_top hn,
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hk i))]
  refine ⟨f, hf, hm, hd, ?_⟩
  rw [obstruction_one_iff g hs L hL]
  change defect g (p + 1) A p = (∑ i, K i) ↔ μ (missed S f) = 0
  rw [hd, add_eq_left, ENNReal.toReal_eq_zero_iff, or_iff_left hn]

theorem kernel_le_defect (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (∑ i, CuspOrbit.kernel g i jointTheory L) ≤
      defect g (p + 1) (Fin.append L (fun _ => 0)) p := by
  obtain ⟨_, _, _, hd, _⟩ := joint_mass hs L hL
  exact hd.symm ▸ le_add_of_nonneg_right ENNReal.toReal_nonneg

end WP.V5.GenuineChildCut.CuspUnique
end
