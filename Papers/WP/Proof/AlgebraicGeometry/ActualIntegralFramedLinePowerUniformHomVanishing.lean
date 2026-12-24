import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualProperIntegralFramedLineEndomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerSectionMorphism

/-! A genuine zero gives a uniform power bound for morphisms back into
the same original positive line on a proper geometric component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev openUnit {X : Scheme.{0}} (W : X.Opens) :=
  SheafOfModules.unit (X.ringCatSheaf.over W)

private theorem frameCoefficient_comp {X : Scheme.{0}} {A B C : X.Modules} (W : X.Opens)
    (a : A.over W ≅ openUnit W) (b : B.over W ≅ openUnit W)
    (c : C.over W ≅ openUnit W) (f : A ⟶ B) (g : B ⟶ C) :
    actualSingleFrameMorphismCoefficient W a c (f ≫ g) =
      actualSingleFrameMorphismCoefficient W a b f *
        actualSingleFrameMorphismCoefficient W b c g := by
  let f' := a.inv ≫ f.over W ≫ b.hom
  let g' := b.inv ≫ g.over W ≫ c.hom
  have h : f' ≫ g' = a.inv ≫ (f ≫ g).over W ≫ c.hom := by
    change (a.inv ≫ f.over W ≫ b.hom) ≫ b.inv ≫ g.over W ≫ c.hom = _
    rw [show (f ≫ g).over W = f.over W ≫ g.over W from
      (SheafOfModules.overFunctor X.ringCatSheaf W).map_comp _ _]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change actualOpenUnitMapCoefficient (a.inv ≫ (f ≫ g).over W ≫ c.hom) =
    actualOpenUnitMapCoefficient f' * actualOpenUnitMapCoefficient g'
  rw [← h]
  change g'.val.app (op (Over.mk (homOfLE (le_rfl : W ≤ W))))
    (actualOpenUnitMapCoefficient f') = _
  rw [actualOpenUnitMap_value g' le_rfl]
  change _ * openCoefficientRestriction (le_rfl : W ≤ W) (actualOpenUnitMapCoefficient g') = _
  rw [openCoefficientRestriction_refl, RingHom.id_apply]

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
  [IsIntegral X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [hProper : IsProper q]
  (L : X.Modules) {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, L.over (O i) ≅ openUnit (O i))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)
private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h

set_option maxRecDepth 2400 in
set_option maxHeartbeats 3300000 in
-- Read both true line powers in their frame at the rational zero.
include q hProper in
/-- The actual line powers of exponent at least two have zero Hom into the
degree-one line, provided an original nonzero section has a genuine rational zero. -/
theorem actualIntegralFramedLinePower_hom_subsingleton_into_degreeOne_of_rationalZero
    (hO : iSup O = ⊤) (t : unit X ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ X) (hy : (Scheme.Modules.pullback y).map t = 0)
    (d : ℕ) (hd : 0 < d) : Subsingleton (power L O F (1 + d) ⟶ power L O F 1) := by
  let x := y (IsLocalRing.closedPoint K)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
  let W := O i
  let a (k : ℕ) := actualFramedLinePower_overFrame L O F k i
  let A (k : ℕ) (j : ι) := (actualOpenFrame_pullbackIso
    (actualFramedLinePower_overFrame L O F k j)).symm
  let z := actualFramedDegreeOneSection L O F hO t
  have hz : z ≠ 0 := actualFramedDegreeOneSection_nonzero L O F hO t ht
  let τ := res (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top le_rfl)
  let c := τ (z.val i)
  have hcUnit : ¬ IsUnit c := by
    intro h
    have hOpen : X.basicOpen c = W := X.basicOpen_of_isUnit h
    have hRes : X.basicOpen c = W ⊓ X.basicOpen (z.val i) :=
      X.basicOpen_res (f := z.val i)
        (homOfLE (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top le_rfl)).op
    have hx : x ∈ X.basicOpen c := hOpen.symm ▸ hi
    rw [hRes] at hx
    exact actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero L O F hO y t hy _
      (Opens.mem_iSup.mpr ⟨i, hx.2⟩)
  let _ : Nonempty W := ⟨⟨x, hi⟩⟩
  let _ : NoetherianSpace ↥W.toScheme := W.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact W.ι := ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
  have hDense : Dense (W : Set X) := W.isOpen.dense ⟨x, hi⟩
  have hc : c ≠ 0 := by
    intro h₀
    have hRes : X.basicOpen c = W ⊓ X.basicOpen (z.val i) :=
      X.basicOpen_res (f := z.val i)
        (homOfLE (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top le_rfl)).op
    have hBot (j : ι) : X.basicOpen (z.val j) = ⊥ := by
      apply bot_unique
      intro y hy
      obtain ⟨w, hw⟩ := nonempty_preirreducible_inter W.isOpen (X.basicOpen (z.val j)).isOpen
        ⟨x, hi⟩ ⟨y, hy⟩
      have hw₀ : w ∈ O j := (X.basicOpen_le (z.val j)).trans inf_le_right hw.2
      have hw₁ : w ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓
          actualZariskiLinePowerSections_chartOpen O (u L O F) z j :=
        ⟨⟨Opens.mem_top _, hw.1, hw₀⟩, hw.2⟩
      rw [← actualZariskiLinePowerSections_chartOpen_overlap O (u L O F) z i j
        (actualOpenFrameTransition O F i j).isUnit] at hw₁
      have hWi : w ∈ W ⊓ X.basicOpen (z.val i) := ⟨hw.1, hw₁.2⟩
      rw [← hRes, h₀, X.basicOpen_zero] at hWi
      exact False.elim hWi
    apply hz
    apply Subtype.ext
    funext j
    exact isNilpotent_iff_eq_zero.mp
      ((X.isNilpotent_iff_basicOpen_eq_bot_of_isCompact (NoetherianSpace.isCompact _) _).mpr
        (hBot j))
  let v : Γ(power L O F d, ⊤) := ⟨fun j => z.val j ^ d, by
    intro j k
    simpa only [map_pow, pow_one, mul_pow] using congrArg (· ^ d) (z.property j k)⟩
  let m := actualZariskiLinePower_mulBySection O (u L O F) (d := 1) v
  have hM : actualSingleFrameMorphismCoefficient W (a 1) (a (1 + d)) m = c ^ d := by
    let s := (actualOpenFrameSections (a 1) le_rfl).symm (1 : Γ(X, W))
    let τ₂ := res (show W ≤ W ⊓ O i from le_inf le_rfl le_rfl)
    have hs : τ₂ (s.val i) = 1 := (actualOpenFrameSections (a 1) le_rfl).apply_symm_apply 1
    change τ₂ ((m.app W s).val i) = _
    rw [actualZariskiLinePower_mulBySection_app_val, map_mul, hs, one_mul,
      ← RingHom.comp_apply, ← openCoefficientRestriction_trans]
    exact map_pow τ (z.val i) d
  have hKill (f : power L O F (1 + d) ⟶ power L O F 1) : f = 0 := by
    let r := actualSingleFrameMorphismCoefficient W (a (1 + d)) (a 1) f
    have hComp : actualSingleFrameMorphismCoefficient W (a 1) (a 1) (m ≫ f) = c ^ d * r := by
      rw [frameCoefficient_comp W (a 1) (a (1 + d)) (a 1), hM]
    have hNonunit : ¬ IsUnit (actualSingleFrameMorphismCoefficient W (a 1) (a 1) (m ≫ f)) := by
      rw [hComp]
      intro h
      have hp := ((Commute.all (c ^ d) r).isUnit_mul_iff.mp h).1
      exact hcUnit ((isUnit_pow_iff hd.ne').mp hp)
    have hEnd := actualProperIntegralLineEndomorphism_zero_of_nonunit_coefficient q
      (power L O F 1) O hO (actualFramedLinePower_overFrame L O F 1) W (a 1) (m ≫ f) hNonunit
    have hz : c ^ d * r = 0 := by
      rw [← hComp, hEnd]
      have hOver : (0 : power L O F 1 ⟶ power L O F 1).over W = 0 := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      rw [actualSingleFrameMorphismCoefficient, hOver, zero_comp, comp_zero]
      unfold actualOpenUnitMapCoefficient
      rfl
    have hr₀ : r = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero d hc)
    exact actualSingleFrameMorphism_eq_zero_of_coefficient_zero W hDense
      (a (1 + d)) (a 1) O hO (A (1 + d)) (A 1) f hr₀
  exact ⟨fun f g => (hKill f).trans (hKill g).symm⟩

include q hProper in
/-- Precomposing the actual degree-one line identification with a genuine
monomorphism gives the same uniform bound for the smaller target. -/
theorem actualIntegralFramedLinePower_hom_subsingleton_of_mono_into_line
    (hO : iSup O = ⊤) (t : unit X ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ X) (hy : (Scheme.Modules.pullback y).map t = 0)
    {M : X.Modules} (f : M ⟶ L) [Mono f] (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (power L O F d ⟶ M) := by
  let E : L ≅ power L O F 1 := actualRankOneCoordinatesIso O F hO ≪≫
    eqToIso (congrArg (actualZariskiGluedLine O)
      (funext₂ (fun i j => (pow_one (u L O F i j)).symm)))
  let d' := d - 1
  have hd' : 0 < d' := by dsimp only [d']; omega
  have hEq : d = 1 + d' := by dsimp only [d']; omega
  have H : Subsingleton (power L O F d ⟶ power L O F 1) := hEq.symm ▸
    actualIntegralFramedLinePower_hom_subsingleton_into_degreeOne_of_rationalZero
      q L O F hO t ht y hy d' hd'
  exact ⟨fun a b => (cancel_mono f).mp ((cancel_mono E.hom).mp
    (H.elim ((a ≫ f) ≫ E.hom) ((b ≫ f) ≫ E.hom)))⟩

end WP.AlgebraicGeometry.MarkedCurves
