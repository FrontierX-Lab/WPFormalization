import Papers.WP.Proof.Geometry.RelativeProjectiveLineReciprocalMorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealFrameBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualProperResidueCoverWindow

/-! Two actual module sections that trivialize their line on a
two-open cover give the original relative projective-line morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

private def pullUnitSection {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}
    (t : unit X ⟶ M) : unit Y ⟶ (Scheme.Modules.pullback f).obj M :=
  (unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map t

private theorem pullUnitSection_comp {X Y Z : Scheme.{0}}
    (v : Z ⟶ Y) (u : Y ⟶ X) {M : X.Modules} (t : unit X ⟶ M) :
    pullUnitSection v (pullUnitSection u t) ≫ (Scheme.Modules.pullbackComp v u).hom.app M =
      pullUnitSection (v ≫ u) t := by
  let P := Scheme.Modules.pullback v
  let Q := Scheme.Modules.pullback u
  let L := Scheme.Modules.pullbackComp v u
  have hUnit : (unitPullbackIso v).inv ≫ P.map (unitPullbackIso u).inv ≫
      L.hom.app (unit X) = (unitPullbackIso (v ≫ u)).inv := by
    apply (cancel_mono (unitPullbackIso (v ≫ u)).hom).mp
    have hh := pullbackUnit_comp v u
    change L.inv.app (unit X) ≫ P.map (unitPullbackIso u).hom ≫
      (unitPullbackIso v).hom = (unitPullbackIso (v ≫ u)).hom at hh
    rw [Category.assoc, Category.assoc, ← hh, L.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id]
    rw [show P.map (𝟙 _) = 𝟙 _ from P.map_id _, Category.id_comp,
      Iso.inv_hom_id, hh,Iso.inv_hom_id]
  rw [pullUnitSection,pullUnitSection,pullUnitSection,Functor.map_comp,
    Category.assoc, Category.assoc]
  have hNat : P.map (Q.map t) ≫ L.hom.app M =
      L.hom.app (unit X) ≫ (Scheme.Modules.pullback (v ≫ u)).map t := L.hom.naturality t
  rw [hNat, reassoc_of% hUnit]

set_option maxHeartbeats 850000 in
-- The calculation compares the same module under the two literal overlap maps.
/-- In actual line frames, the two ratios are reciprocal on the genuine
intersection of the source opens. -/
theorem generatedLine_ratios_reciprocal {X : Scheme.{0}} {M : X.Modules}
    (U : Bool → X.Opens) (t : Bool → (unit X ⟶ M))
    (a : ∀ b, unit (U b).toScheme ≅ (Scheme.Modules.pullback (U b).ι).obj M)
    (ha : ∀ b, (a b).hom = pullUnitSection (U b).ι (t b)) :
    let s (b : Bool) := unitCoefficient (pullUnitSection (U b).ι (t (!b)) ≫ (a b).inv)
    (pullback.fst (U false).ι (U true).ι).appTop (s false) *
      (pullback.snd (U false).ι (U true).ι).appTop (s true) = 1 := by
  let W := pullback (U false).ι (U true).ι
  let v (b : Bool) : W ⟶ (U b).toScheme :=
    match b with
    | false => pullback.fst _ _
    | true => pullback.snd _ _
  let h : W ⟶ X := v false ≫ (U false).ι
  have hv (b : Bool) : v b ≫ (U b).ι = h := by
    cases b
    · rfl
    · exact (pullback.condition (f := (U false).ι) (g := (U true).ι)).symm
  let L (b : Bool) : (Scheme.Modules.pullback (v b)).obj
      ((Scheme.Modules.pullback (U b).ι).obj M) ≅ (Scheme.Modules.pullback h).obj M :=
    (Scheme.Modules.pullbackComp (v b) (U b).ι).app M ≪≫
      (Scheme.Modules.pullbackCongr (hv b)).app M
  let A (b : Bool) : unit W ≅ (Scheme.Modules.pullback h).obj M :=
    (unitPullbackIso (v b)).symm ≪≫ (Scheme.Modules.pullback (v b)).mapIso (a b) ≪≫ L b
  have hTransport (b c : Bool) :
      pullUnitSection (v b) (pullUnitSection (U b).ι (t c)) ≫
        (L b).hom = pullUnitSection h (t c) := by
    dsimp only [L,Iso.trans_hom]
    rw [← Category.assoc]
    change (pullUnitSection (v b) (pullUnitSection (U b).ι (t c)) ≫
      (Scheme.Modules.pullbackComp (v b) (U b).ι).hom.app M) ≫
        (Scheme.Modules.pullbackCongr (hv b)).hom.app M = _
    rw [pullUnitSection_comp]
    let g := v b ≫ (U b).ι
    have heq (k : W ⟶ X) (hk : g = k) :
        pullUnitSection g (t c) ≫ (Scheme.Modules.pullbackCongr hk).hom.app M =
          pullUnitSection k (t c) := by
      subst k
      simp [Scheme.Modules.pullbackCongr]
    exact heq h (hv b)
  have hAHom (b : Bool) : (A b).hom = pullUnitSection h (t b) := by
    rw [← hTransport b b, ← ha b]
    rfl
  have hrs (b : Bool) :
      (v b).appTop (unitCoefficient (pullUnitSection (U b).ι (t (!b)) ≫ (a b).inv)) =
        unitCoefficient ((A (!b)).hom ≫ (A b).inv) := by
    rw [← unitCoefficient_pullback]
    congr 1
    have hh := hTransport b (!b)
    rw [← hAHom (!b)] at hh
    change _ = (A (!b)).hom ≫
      ((L b).inv ≫ (Scheme.Modules.pullback (v b)).map (a b).inv ≫ (unitPullbackIso (v b)).hom)
    rw [← hh, Category.assoc, Iso.hom_inv_id_assoc, pullUnitSection, Functor.map_comp,
      Category.assoc]
    exact (Category.assoc _ _ _).symm
  change (v false).appTop (unitCoefficient (pullUnitSection (U false).ι (t true) ≫ (a false).inv)) *
    (v true).appTop (unitCoefficient (pullUnitSection (U true).ι (t false) ≫ (a true).inv)) = 1
  have hf := hrs false
  have ht := hrs true
  simp only [Bool.not_false, Bool.not_true] at hf ht
  rw [hf, ht, ← unitCoefficient_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]
  rfl

/-- The actual relative projective-line morphism defined by two original
sections wherever each chosen section trivializes its line. -/
theorem existsUnique_relativeMorphism_of_generatingSections
    (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)
    {X : Scheme.{0}} {M : X.Modules} (q : X ⟶ Spec (CommRingCat.of R))
    (U : Bool → X.Opens) (hU : U false ⊔ U true = ⊤) (t : Bool → (unit X ⟶ M))
    (a : ∀ b, unit (U b).toScheme ≅ (Scheme.Modules.pullback (U b).ι).obj M)
    (ha : ∀ b, (a b).hom = pullUnitSection (U b).ι (t b)) :
    ∃! e : X ⟶ Line K R ρ, (e ≫ toBase K R ρ = q) ∧
      ∀ b : Bool, (U b).ι ≫ e = sectionMorphism ((U b).ι ≫ q)
        (unitCoefficient (pullUnitSection (U b).ι (t (!b)) ≫ (a b).inv)) ≫
          polynomialChart K R ρ b := by
  let s (b : Bool) := unitCoefficient (pullUnitSection (U b).ι (t (!b)) ≫ (a b).inv)
  exact existsUnique_relativeMorphism_of_reciprocalSections K R ρ q U s hU
    (generatedLine_ratios_reciprocal U t a ha)

private theorem pullUnitSection_restrict_isIso {X Y : Scheme.{0}} (j : Y ⟶ X)
    (U : X.Opens) {M : X.Modules} (t : unit X ⟶ M)
    [IsIso (pullUnitSection U.ι t)] :
    IsIso (pullUnitSection ((j ⁻¹ᵁ U).ι) (pullUnitSection j t)) := by
  let V := j ⁻¹ᵁ U
  let v := j.resLE U V le_rfl
  have h : v ≫ U.ι = V.ι ≫ j := j.resLE_comp_ι (U := U) (V := V) le_rfl
  let : IsIso (pullUnitSection v (pullUnitSection U.ι t)) := by
    change IsIso ((unitPullbackIso v).inv ≫ (Scheme.Modules.pullback v).map (pullUnitSection U.ι t))
    infer_instance
  have hs : IsIso (pullUnitSection (v ≫ U.ι) t) := by
    rw [← pullUnitSection_comp]
    infer_instance
  rw [h, ← pullUnitSection_comp] at hs
  exact IsIso.of_isIso_comp_right (pullUnitSection V.ι (pullUnitSection j t))
    ((Scheme.Modules.pullbackComp V.ι j).hom.app M)

/-- If the genuine original sections generate their line over an actual residue fibre,
the projective coordinate map is defined after shrinking its proper base. -/
theorem exists_relativeMorphism_near_residueFibre_of_generatingSections
    (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)
    {X : Scheme.{0}} {M : X.Modules} (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]
    (s : Spec (CommRingCat.of R)) (U : Bool → X.Opens)
    (hU : Set.range (q.fiberι s) ⊆ U false ⊔ U true) (t : Bool → (unit X ⟶ M))
    (a : ∀ b, unit (U b).toScheme ≅ (Scheme.Modules.pullback (U b).ι).obj M)
    (ha : ∀ b, (a b).hom = pullUnitSection (U b).ι (t b)) :
    ∃ V : (Spec (CommRingCat.of R)).Opens, s ∈ V ∧
      ∃ e : (q ⁻¹ᵁ V).toScheme ⟶ Line K R ρ, e ≫ toBase K R ρ = (q ⁻¹ᵁ V).ι ≫ q := by
  obtain ⟨V,hV,hCov⟩ := actualProper_residueFibre_open_neighbourhood q s (U false ⊔ U true) hU
  let j := (q ⁻¹ᵁ V).ι
  let W (b : Bool) := j ⁻¹ᵁ U b
  let t' (b : Bool) := pullUnitSection j (t b)
  have hW : W false ⊔ W true = ⊤ := by
    apply top_unique
    intro x _
    have hx : j x ∈ U false ⊔ U true := hCov x.prop
    exact hx
  have hIso (b : Bool) : IsIso (pullUnitSection (W b).ι (t' b)) := by
    let : IsIso (pullUnitSection (U b).ι (t b)) := by rw [← ha b]; infer_instance
    exact pullUnitSection_restrict_isIso j (U b) (t b)
  let a' (b : Bool) := @asIso _ _ _ _ (pullUnitSection (W b).ι (t' b)) (hIso b)
  obtain ⟨e,he,_⟩ := existsUnique_relativeMorphism_of_generatingSections K R ρ
    (j ≫ q) W hW t' a' (fun _ => rfl)
  exact ⟨V,hV,e,he.1⟩

/-- The actual unit-source section pullback commutes with composition of
scheme morphisms through the canonical module pullback comparison. -/
theorem actualUnitSourceSection_pullbackComp {X Y Z : Scheme.{0}} (v : Z ⟶ Y) (u : Y ⟶ X)
    {M : X.Modules} (t : unit X ⟶ M) :
    (unitPullbackIso v).inv ≫ (Scheme.Modules.pullback v).map
      ((unitPullbackIso u).inv ≫ (Scheme.Modules.pullback u).map t) ≫
        (Scheme.Modules.pullbackComp v u).hom.app M =
      (unitPullbackIso (v ≫ u)).inv ≫ (Scheme.Modules.pullback (v ≫ u)).map t :=
  pullUnitSection_comp v u t

end WP.AlgebraicGeometry.MarkedCurves
