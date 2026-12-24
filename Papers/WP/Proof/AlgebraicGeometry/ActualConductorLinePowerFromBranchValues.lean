import Papers.WP.Proof.AlgebraicGeometry.ActualConductorLinePowerSectionDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenCoefficientEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameNaturality
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! A section on the true normalization descends when its original
field values on all branches over each original node agree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X N D B : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  (f : N ⟶ X) (g : D ⟶ X) (a : B ⟶ N) (b : B ⟶ D) (h : a ≫ f = b ≫ g)
  [LocallyOfFiniteType g] [LocallyOfFiniteType (a ≫ f)]
  [Finite ↥B] [IsReduced B] [Finite ↥D] [IsReduced D]
  [IsReduced X] [Surjective f] [QuasiCompact f]
  (hS : ActualConductorSectionPullback a b f g h)
  {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev W (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev res {Y : Scheme.{0}} {U V : Y.Opens} (k : V ≤ U) :=
  (Y.presheaf.map (homOfLE k).op).hom
private abbrev Oₙ (i : ι) := f ⁻¹ᵁ O i
private abbrev uₙ := actualZariskiGluedLine_restrictTransition O u f

omit [LocallyOfFiniteType g] [LocallyOfFiniteType (a ≫ f)]
  [Finite ↥B] [IsReduced B] [Finite ↥D] [IsReduced D] in
include hS in
private theorem exists_of_compatible_coefficients {d : ℕ}
    (s : actualZariskiLinePowerSections (Oₙ f O) (uₙ f O u) d)
    (t : ∀ i, Γ(D, g ⁻¹ᵁ W O i))
    (hCompat : ∀ i,
      a.appLE (f ⁻¹ᵁ W O i) ((a ≫ f) ⁻¹ᵁ W O i) le_rfl (s.val i) =
        b.appLE (g ⁻¹ᵁ W O i) ((a ≫ f) ⁻¹ᵁ W O i) (by rw [h]; exact le_rfl) (t i)) :
    ∃ z : actualZariskiLinePowerSections O u d,
      actualZariskiLinePowerSections_pullback O u f d z = s := by
  choose c hc using fun i => ExistsUnique.exists
    (actualConductorSections_existsUnique f g a b h hS (W O i) _ _ (hCompat i))
  let z : actualZariskiLinePowerSections O u d := ⟨c, by
    intro i j
    let T := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
    let l : T ≤ W O i := inf_le_inf_left _ inf_le_left
    let r : T ≤ W O j := inf_le_inf_left _ inf_le_right
    let k : T ≤ O i ⊓ O j := inf_le_right
    let _ : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
    change res l (c i) = res k (u i j ^ d) * res r (c j)
    apply f.app_injective T
    have hRes {V U : X.Opens} (e : V ≤ U) (x : Γ(X, U)) :
        f.app V (res e x) = res (f.preimage_mono e) (f.app U x) :=
      ConcreteCategory.congr_hom (f.naturality (homOfLE e).op) x
    rw [map_mul, hRes l, hRes k, hRes r, (hc i).1, (hc j).1, map_pow]
    exact s.property i j⟩
  exact ⟨z, Subtype.ext (funext fun i => (hc i).1)⟩

private abbrev pD (x : D) := finiteReducedScheme_rationalPoint (g ≫ q) x
private abbrev pB (x : B) := finiteReducedScheme_rationalPoint ((a ≫ f) ≫ q) x

omit [IsReduced B] [IsReduced D] [IsReduced X] [Surjective f] [QuasiCompact f] in
include h in
private theorem pB_descends (x : B) : pB q f a x ≫ b = pD q g (b x) := by
  apply ext_of_apply_closedPoint_eq (g ≫ q)
  · calc
      (pB q f a x ≫ b) ≫ g ≫ q = pB q f a x ≫ (b ≫ g) ≫ q := by
        simp only [Category.assoc]
      _ = 𝟙 _ := by rw [← h, finiteReducedScheme_rationalPoint_ground]
  · exact finiteReducedScheme_rationalPoint_ground (g ≫ q) (b x)
  · rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply,
      finiteReducedScheme_rationalPoint_apply]

include h hS

set_option maxHeartbeats 2200000 in
-- The original finite reduced singular coefficients are interpolated from the common residue
-- in each original chart; the original affine conductor square then descends them.
/-- Compatible literal rational field values in each original frame
suffice to descend the actual original normalized power section. -/
theorem actualConductorLinePowerSection_exists_of_rationalBranchValues {d : ℕ}
    (s : actualZariskiLinePowerSections (Oₙ f O) (uₙ f O u) d)
    (v : ∀ i, ↥(g ⁻¹ᵁ W O i) → K)
    (hv : ∀ (i : ι) (x : B) (hx : x ∈ (a ≫ f) ⁻¹ᵁ W O i),
      let pb := pB q f a x
      let hn : ⊤ ≤ (pb ≫ a) ⁻¹ᵁ ((⊤ : N.Opens) ⊓ Oₙ f O i) :=
        actualRationalPoint_top_le_preimage (pb ≫ a) (by
          rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
          exact hx)
      actualLinePowerRationalFrameEvaluation (Oₙ f O) (uₙ f O u) (pb ≫ a) hn s =
        v i ⟨b x, by
          change x ∈ (b ≫ g) ⁻¹ᵁ W O i
          rwa [← h]⟩) :
    ∃ z : actualZariskiLinePowerSections O u d,
      actualZariskiLinePowerSections_pullback O u f d z = s := by
  choose t ht using fun i => ExistsUnique.exists
    (actualFiniteReducedScheme_openSection_existsUnique_evaluation (g ≫ q) (g ⁻¹ᵁ W O i) (v i))
  apply exists_of_compatible_coefficients f g a b h hS O u s t
  intro i
  let V := (a ≫ f) ⁻¹ᵁ W O i
  let c := a.appLE (f ⁻¹ᵁ W O i) V le_rfl (s.val i)
  let e : V ≤ b ⁻¹ᵁ (g ⁻¹ᵁ W O i) := by
    change (a ≫ f) ⁻¹ᵁ W O i ≤ (b ≫ g) ⁻¹ᵁ W O i
    rw [h]
  let z := b.appLE (g ⁻¹ᵁ W O i) V e (t i)
  obtain ⟨w, hw, hwUnique⟩ := actualFiniteReducedScheme_openSection_existsUnique_evaluation
    ((a ≫ f) ≫ q) V (fun x => v i ⟨b x.val, e x.property⟩)
  have hc : c = w := by
    apply hwUnique
    intro x
    let pb := pB q f a x.val
    have hx : pb (IsLocalRing.closedPoint K) ∈ V := by
      rw [finiteReducedScheme_rationalPoint_apply]
      exact x.property
    let hp := actualRationalPoint_top_le_preimage pb hx
    let hn := actualRationalPoint_top_le_preimage (pb ≫ a)
      (show (pb ≫ a) (IsLocalRing.closedPoint K) ∈ f ⁻¹ᵁ W O i from hx)
    change actualRationalOpenCoefficientEvaluation pb hp c = _
    rw [show c = a.appLE (f ⁻¹ᵁ W O i) V le_rfl (s.val i) from rfl,
      actualRationalOpenCoefficientEvaluation_appLE a pb
        (U := f ⁻¹ᵁ W O i) (V := V) le_rfl hp hn]
    exact hv i x.val x.property
  have hz : z = w := by
    apply hwUnique
    intro x
    let pb := pB q f a x.val
    let pd := pD q g (b x.val)
    let hp := actualRationalPoint_top_le_preimage pb
      (show pb (IsLocalRing.closedPoint K) ∈ V from by
        rw [finiteReducedScheme_rationalPoint_apply]
        exact x.property)
    let hpD := actualRationalPoint_top_le_preimage (pb ≫ b)
      (show (pb ≫ b) (IsLocalRing.closedPoint K) ∈ g ⁻¹ᵁ W O i from by
        rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
        exact e x.property)
    change actualRationalOpenCoefficientEvaluation pb hp z = _
    rw [show z = b.appLE (g ⁻¹ᵁ W O i) V e (t i) from rfl,
      actualRationalOpenCoefficientEvaluation_appLE b pb e hp hpD,
      actualRationalOpenCoefficientEvaluation_congr (pB_descends q f g a b h x.val)]
    exact ht i ⟨b x.val, e x.property⟩
  exact hc.trans hz.symm

/-- A single original frame at each singular point suffices to read
the common branch residue. All other frames use the literal original
transition unit on that point. -/
theorem actualConductorLinePowerSection_exists_of_oneFrameBranchValues {d : ℕ}
    (s : actualZariskiLinePowerSections (Oₙ f O) (uₙ f O u) d)
    (j : D → ι) (hj : ∀ y : D, g y ∈ W O (j y)) (v : D → K)
    (hv : ∀ x : B,
      let pb := pB q f a x
      let hn : ⊤ ≤ (pb ≫ a) ⁻¹ᵁ ((⊤ : N.Opens) ⊓ Oₙ f O (j (b x))) :=
        actualRationalPoint_top_le_preimage (pb ≫ a) (by
          rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
          change (a ≫ f) x ∈ W O (j (b x))
          rw [h]
          exact hj (b x))
      actualLinePowerRationalFrameEvaluation (Oₙ f O) (uₙ f O u) (pb ≫ a) hn s = v (b x)) :
    ∃ z : actualZariskiLinePowerSections O u d,
      actualZariskiLinePowerSections_pullback O u f d z = s := by
  let φ (i : ι) (y : ↥(g ⁻¹ᵁ W O i)) :=
    let p := pD q g y.val ≫ g
    let hy : ⊤ ≤ p ⁻¹ᵁ (O i ⊓ O (j y.val)) :=
      actualRationalPoint_top_le_preimage p (by
        rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
        exact ⟨y.property.2, (hj y.val).2⟩)
    (actualRationalOpenCoefficientEvaluation p hy (u i (j y.val))) ^ d * v y.val
  apply actualConductorLinePowerSection_exists_of_rationalBranchValues q f g a b h hS O u s φ
  intro i x hx
  let pb := pB q f a x
  let pn := pb ≫ a
  let pd := pD q g (b x)
  have hf : pn ≫ f = pd ≫ g := by
    unfold pn
    rw [Category.assoc, h, ← Category.assoc, pB_descends q f g a b h]
  let hi := actualRationalPoint_top_le_preimage pn
    (show pn (IsLocalRing.closedPoint K) ∈ f ⁻¹ᵁ W O i by
      rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
      exact hx)
  let hk := actualRationalPoint_top_le_preimage pn
    (show pn (IsLocalRing.closedPoint K) ∈ f ⁻¹ᵁ W O (j (b x)) by
      rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
      change (a ≫ f) x ∈ W O (j (b x))
      rw [h]
      exact hj (b x))
  let hik := actualRationalPoint_top_le_preimage pn
    (show pn (IsLocalRing.closedPoint K) ∈ f ⁻¹ᵁ (O i ⊓ O (j (b x))) by
      rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
      change (a ≫ f) x ∈ O i ⊓ O (j (b x))
      exact ⟨hx.2, (show (a ≫ f) x ∈ W O (j (b x)) from by rw [h]; exact hj (b x)).2⟩)
  let hOrig := actualRationalPoint_top_le_preimage (pn ≫ f)
    (show (pn ≫ f) (IsLocalRing.closedPoint K) ∈ O i ⊓ O (j (b x)) from hik (Opens.mem_top _))
  change actualLinePowerRationalFrameEvaluation (Oₙ f O) (uₙ f O u) pn hi s = _
  rw [actualLinePowerRationalFrameEvaluation_transition (Oₙ f O) (uₙ f O u) pn hi hk hik s]
  change (actualRationalOpenCoefficientEvaluation pn hik
      (f.app (O i ⊓ O (j (b x))) (u i (j (b x))))) ^ d *
    actualLinePowerRationalFrameEvaluation (Oₙ f O) (uₙ f O u) pn hk s = _
  rw [show f.app (O i ⊓ O (j (b x))) = f.appLE (O i ⊓ O (j (b x))) _ le_rfl
      from Scheme.Hom.app_eq_appLE f,
    actualRationalOpenCoefficientEvaluation_appLE f pn
      (U := O i ⊓ O (j (b x))) le_rfl hik hOrig,
    actualRationalOpenCoefficientEvaluation_congr hf, hv x]

end WP.AlgebraicGeometry.MarkedCurves
