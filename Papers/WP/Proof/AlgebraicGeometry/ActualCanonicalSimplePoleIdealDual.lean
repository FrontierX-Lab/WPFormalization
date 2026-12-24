import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSimplePole
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSheafQuotient

/-! Multiplication by the normalized pole descends through the canonical
contraction to a linear form on the actual ideal of the retained point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace ActualMarkSimplePole

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]

private abbrev res {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction (X := X) h

private theorem res_res {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : res k (res h z) = res (k.trans h) z := by
  unfold res
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

private theorem glue {U V W : X.Opens} (hU : U ≤ W) (hV : V ≤ W) (hc : W ≤ U ⊔ V)
    (z : Γ(X, U)) (w : Γ(X, V))
    (he : res (inf_le_left : U ⊓ V ≤ U) z = res (inf_le_right : U ⊓ V ≤ V) w) :
    ∃ y : Γ(X, W), res hU y = z ∧ res hV y = w := by
  let O : Bool → X.Opens | false => U | true => V
  let b : ∀ i, Γ(X, O i) | false => z | true => w
  have hO : W ≤ iSup O := by simpa only [iSup_bool_eq, O, sup_comm] using hc
  have h : ∀ i, O i ≤ W | false => hU | true => hV
  have hb : TopCat.Presheaf.IsCompatible X.presheaf O b := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · let k : V ⊓ U ≤ U ⊓ V := (inf_comm V U).le
      have ha := congrArg (res k) he
      rw [res_res, res_res] at ha
      exact ha.symm
    · rfl
  obtain ⟨y,hy,_⟩ := X.sheaf.existsUnique_gluing' O W (fun i => homOfLE (h i)) hO b hb
  exact ⟨y,hy false,hy true⟩

variable (c : X ⟶ Y) (B : Y.affineOpens)
    (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val))

private abbrev W := c ⁻¹ᵁ B.val
private abbrev V := W c B ⊓ actualSectionComplement σ
private abbrev A := Γ(Y, B.val)
private abbrev I := (σ ≫ c).ker.ideal B

/-- The original coefficient map to the pole chart. -/
def onChart : A B →+* Γ(X, s.U.val) :=
  (res s.inside).comp (c.app B.val).hom

/-- The original coefficient map to the true complement of the pole. -/
def offMark : A B →+* Γ(X, V (σ := σ) c B) :=
  (res inf_le_left).comp (c.app B.val).hom

private theorem chart_dvd [IsClosedImmersion (σ ≫ c)] (x : I (σ := σ) c B) :
    s.t ∣ onChart c B s x.val := by
  rw [← Ideal.mem_span_singleton, ← s.generator, σ.ker_apply]
  have hx := x.property
  change x.val ∈ (σ ≫ c).ker.ideal B at hx
  rw [(σ ≫ c).ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app] at hx
  rw [RingHom.mem_ker]
  have he : σ.app s.U.val (res s.inside (c.app B.val x.val)) =
      openCoefficientRestriction (σ.preimage_mono s.inside)
        (σ.app (W c B) (c.app B.val x.val)) :=
    ConcreteCategory.congr_hom (σ.naturality (homOfLE s.inside).op) (c.app B.val x.val)
  change σ.app (W c B) (c.app B.val x.val) = 0 at hx
  rw [hx,map_zero] at he
  exact he

include s in
private theorem cover : W c B ≤ s.U.val ⊔ V (σ := σ) c B := by
  intro x hx
  by_cases h : x ∈ Set.range σ
  · exact Or.inl (s.covers h)
  · exact Or.inr ⟨hx,h⟩

private abbrev agrees (x : I (σ := σ) c B) (y : A B) :=
  s.t * onChart c B s y = onChart c B s x.val * (1 + s.t * s.a) ∧
    offMark (σ := σ) c B y = offMark (σ := σ) c B x.val * s.f

set_option maxHeartbeats 1800000 in
-- The pole cancels exactly against every equation of the retained section.
private theorem existsUnique_product [IsClosedImmersion (σ ≫ c)] [IsIso (c.app B.val)]
    (x : I (σ := σ) c B) : ∃! y : A B, agrees c B s x y := by
  let V' := V (σ := σ) c B
  let D := s.U.val ⊓ V'
  let E := s.U.val ⊓ actualSectionComplement σ
  let l : D ≤ s.U.val := inf_le_left
  let r : D ≤ V' := inf_le_right
  let k : D ≤ E := le_inf l (r.trans inf_le_right)
  let m : V' ≤ W c B := inf_le_left
  obtain ⟨d,hd⟩ := chart_dvd c B s x
  let z := d * (1 + s.t * s.a)
  let w := offMark (σ := σ) c B x.val * s.f
  have hD : res l (onChart c B s x.val) = res r (offMark (σ := σ) c B x.val) := by
    change res l (res s.inside (c.app B.val x.val)) = res r (res m (c.app B.val x.val))
    rw [res_res, res_res]
  have he : res l z = res r w := by
    have hp := congrArg (res k) s.pole
    rw [map_mul, res_res, res_res, res_res] at hp
    dsimp only [z,w]
    rw [map_mul, map_mul (res r), ← hD, hd, map_mul, ← hp]
    rw [← mul_assoc, mul_comm (res l d)]
  obtain ⟨b,hz,hw⟩ := glue s.inside m (cover c B s) z w he
  obtain ⟨y,hy⟩ := (ConcreteCategory.isIso_iff_bijective (c.app B.val)).mp
    (inferInstance : IsIso (c.app B.val)) |>.2 b
  have hyU : onChart c B s y = z := (congrArg (res s.inside) hy).trans hz
  have hyV : offMark (σ := σ) c B y = w := (congrArg (res m) hy).trans hw
  have hxy : agrees c B s x y := by
    refine ⟨?_,hyV⟩
    rw [hyU,hd,mul_assoc]
  refine ⟨y,hxy,?_⟩
  intro y' hy'
  apply ((ConcreteCategory.isIso_iff_bijective (c.app B.val)).mp inferInstance).1
  apply X.sheaf.eq_of_locally_eq₂ (homOfLE s.inside) (homOfLE m) (cover c B s)
  · exact s.regular.left (hy'.1.trans hxy.1.symm)
  · exact hy'.2.trans hxy.2.symm

variable [IsClosedImmersion (σ ≫ c)] [IsIso (c.app B.val)]

include s in
/-- The actual ideal dual element obtained by multiplying by the pole and
descending the resulting regular function through the contraction. -/
def toIdealDual : Module.Dual (A B) (I (σ := σ) c B) where
  toFun x := (existsUnique_product c B s x).exists.choose
  map_add' x y := by
    let h := existsUnique_product c B s (x + y)
    apply h.unique h.exists.choose_spec
    obtain ⟨hx,hx'⟩ := (existsUnique_product c B s x).exists.choose_spec
    obtain ⟨hy,hy'⟩ := (existsUnique_product c B s y).exists.choose_spec
    constructor
    · rw [map_add, mul_add, hx, hy, Submodule.coe_add, map_add, add_mul]
    · rw [map_add, hx', hy', Submodule.coe_add, map_add, add_mul]
  map_smul' b x := by
    let h := existsUnique_product c B s (b • x)
    apply h.unique h.exists.choose_spec
    obtain ⟨hx,hx'⟩ := (existsUnique_product c B s x).exists.choose_spec
    constructor
    · rw [RingHom.id_apply, smul_eq_mul, map_mul, mul_left_comm, hx, Submodule.coe_smul_of_tower,
        smul_eq_mul, map_mul, mul_assoc]
    · rw [RingHom.id_apply, smul_eq_mul, map_mul, hx', Submodule.coe_smul_of_tower, smul_eq_mul,
        map_mul, mul_assoc]

/-- The descended linear form has normalized principal part on the original chart. -/
theorem toIdealDual_onChart (x : I (σ := σ) c B) :
    s.t * onChart c B s (toIdealDual c B s x) = onChart c B s x.val * (1 + s.t * s.a) :=
  (existsUnique_product c B s x).exists.choose_spec.1

/-- Off the section the descended formal pairing is the actual product. -/
theorem toIdealDual_offMark (x : I (σ := σ) c B) :
    offMark (σ := σ) c B (toIdealDual c B s x) = offMark (σ := σ) c B x.val * s.f :=
  (existsUnique_product c B s x).exists.choose_spec.2

end ActualMarkSimplePole

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev σ := F.prestable.marks 0
private abbrev p := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev hunit (i j : Fin m) : IsUnit (u F O A i j) :=
  (actualOpenFrameTransition O A i j).isUnit
private abbrev G := actualAffineSectionRing_grade (p F) O (u F O A)
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F) (hunit F O A)

open ActualMarkSimplePole

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4300000 in
-- Use the structure sheaf quotient on the actual original image, without a fibre reduction.
/-- A genuine dual coefficient on an affine neighborhood of the retained
mark, with both evaluation identities on the original marked curve. -/
theorem actualForgetOnlyMarkCanonical_exists_simplePoleIdealDual
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    letI := stableMarked_section_isClosedImmersion F 0
    let c := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
    ∃ (B : (a F O A).image.affineOpens) (s : ActualMarkSimplePole (σ F) (c ⁻¹ᵁ B.val))
      (τ : Module.Dual Γ((a F O A).image, B.val) ((σ F ≫ c).ker.ideal B)),
      ∀ x, s.t * onChart c B s (τ x) = onChart c B s x.val * (1 + s.t * s.a) ∧
        offMark (σ := σ F) c B (τ x) = offMark (σ := σ F) c B x.val * s.f := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let c := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
  obtain ⟨B,⟨s⟩⟩ := actualForgetOnlyMarkCanonical_exists_simplePole F O A hO hAff hRange
  have h := actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient F O A hO hAff hRange
  let : IsIso (c.app B.val) := h.2 B.val
  let q := (a F O A).imageι ≫ gradedProjToCoefficients (G F O A)
  have he : c ≫ q = p F :=
    (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F O A
      hO hAff hRange).2.2.2.1
  let : IsSeparated q := by unfold q gradedProjToCoefficients; infer_instance
  let : IsClosedImmersion ((σ F ≫ c) ≫ q) := by
    rw [Category.assoc, he, show σ F ≫ p F = 𝟙 _ from F.prestable.section_eq 0]
    infer_instance
  let : IsClosedImmersion (σ F ≫ c) := IsClosedImmersion.of_comp _ q
  exact ⟨B,s,toIdealDual c B s,fun x =>
    ⟨toIdealDual_onChart c B s x, toIdealDual_offMark c B s x⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
