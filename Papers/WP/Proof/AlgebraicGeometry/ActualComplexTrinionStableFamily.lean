import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies
import Papers.WP.Proof.Geometry.ActualPointedStableConicBaseChange
import Papers.WP.Proof.Geometry.Node.MarkedFibreThreePointConsumers

/-! The standard ordered algebraic trinion is a genuine stable marked
family over every complex base. Its fibres are the actual projective lines
with the three original sections and have trivial marked automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry WP.Geometry.Prestable WP.Geometry.MarkedFibreRigidity
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

private def twoEvaluation : Polynomial ℂ →+* ℂ :=
  (Polynomial.aeval (2 : ℂ)).toRingHom

private def trinionParameter : Spec (CommRingCat.of ℂ) ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ :=
  GeneralMarkedFibre.openPoint ℂ ℂ twoEvaluation (by
    change Polynomial.aeval (2 : ℂ) Polynomial.X ≠ 1
    simp)

private def trinionParameters {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ)) :
    S ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ := q ≫ trinionParameter

private theorem trinionParameter_scalarValue {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ))
    (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S) :
    GeneralFieldFibre.scalarValue ℂ L (inducedFieldMap ℂ (trinionParameters q) L y) =
      (Spec.preimage (y ≫ q)).hom (2 : ℂ) := by
  change (Spec.preimage ((y ≫ (q ≫ trinionParameter)) ≫
    ProjectiveMarkedSmoothing.baseEmbedding ℂ)).hom Polynomial.X = _
  have hTriangle :
      trinionParameter ≫ ProjectiveMarkedSmoothing.baseEmbedding ℂ =
        Spec.map (CommRingCat.ofHom twoEvaluation) :=
    GeneralMarkedFibre.openPoint_embedding ℂ ℂ twoEvaluation _
  rw [Category.assoc, Category.assoc, hTriangle, ← Category.assoc y q, Spec.preimage_comp,
    Spec.preimage_map]
  change (Spec.preimage (y ≫ q)).hom (twoEvaluation Polynomial.X) = _
  simp [twoEvaluation]

private def trinionMarkIndex : Fin 3 ↪ Fin 4 := (2 : Fin 4).succAboveEmb

/-- Take the same original smooth fibre at the parameter two and retain
the actual sections with indices 0, 1 and 3. -/
def complexTrinionPrestableFamily {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ)) :
    PointedPrestableFamily S 0 3 :=
  let F := actualPointedPrestableFamily ℂ (trinionParameters q)
  ⟨F.curve,F.projection,F.proper,F.flat,F.lfp,F.connected,F.reduced,F.geometricFibres,
    F.marks ∘ trinionMarkIndex,fun i => F.section_eq (trinionMarkIndex i),
    fun _ _ h => F.disjoint (trinionMarkIndex.injective.ne h),
    fun i => F.smoothMarks (trinionMarkIndex i)⟩

section Fibres

variable {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ))
  (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S)

local notation "X" => pullback (complexTrinionPrestableFamily q).projection y
local notation "p" => pullback.snd (complexTrinionPrestableFamily q).projection y
local notation "ρ" => inducedFieldMap ℂ (trinionParameters q) L y
local notation "s" => fibreMarks (complexTrinionPrestableFamily q) y

private theorem trinionParameter_nonzero : GeneralFieldFibre.scalarValue ℂ L ρ ≠ 0 := by
  rw [trinionParameter_scalarValue]
  let f := (Spec.preimage (y ≫ q)).hom
  intro h
  have hZero : (2 : ℂ) = 0 := f.injective (h.trans f.map_zero.symm)
  norm_num at hZero

private def trinionFibreComparison : X ≅ GeneralFieldFibre.Fibre ℂ L ρ :=
  geometricFibreIso ℂ (trinionParameters q) L y

private theorem trinionFibreComparison_ground :
    (trinionFibreComparison q L y).hom ≫ GeneralFieldFibre.structureMorphism ℂ L ρ = p :=
  geometricFibreIso_ground ℂ (trinionParameters q) L y

private theorem trinionFibreComparison_mark (i : Fin 3) :
    s i ≫ (trinionFibreComparison q L y).hom =
      GeneralMarkedFibre.fieldMark ℂ L ρ (trinionMarkIndex i) :=
  ComponentStability.actualFibreMarks_original ℂ (trinionParameters q) L y (trinionMarkIndex i)

/-- The actual standard trinion has the actual projective line on every
geometric fibre, with the original field structure morphism. -/
def complexTrinionGeometricFibreIso : X ≅ ProjectiveNodeComponents.projectiveLine L :=
  (trinionFibreComparison q L y).trans
    (GeneralFibreGlobal.nonzeroFibreIso ℂ L ρ (trinionParameter_nonzero q L y))

theorem complexTrinionGeometricFibreIso_ground :
    (complexTrinionGeometricFibreIso q L y).hom ≫
      NonzeroProjectiveLine.lineStructureMorphism L = p := by
  let I := GeneralFibreGlobal.nonzeroFibreIso ℂ L ρ (trinionParameter_nonzero q L y)
  have hI := GeneralFibreGlobal.nonzeroFibreIso_inv_ground ℂ L ρ (trinionParameter_nonzero q L y)
  have hGround : I.hom ≫ NonzeroProjectiveLine.lineStructureMorphism L =
      GeneralFieldFibre.structureMorphism ℂ L ρ := by
    rw [← hI, Iso.hom_inv_id_assoc]
  change ((trinionFibreComparison q L y).hom ≫ I.hom) ≫ _ = _
  rw [Category.assoc,hGround,trinionFibreComparison_ground]

/-- The three standard marked points in the order of the retained sections. -/
def complexTrinionProjectiveMarks (L : Type) [Field L] :
    Fin 3 → (Spec (CommRingCat.of L) ⟶ ProjectiveNodeComponents.projectiveLine L) :=
  ![affinePoint L 0, infinityPoint L, affinePoint L 1]

theorem complexTrinionGeometricFibreIso_mark (i : Fin 3) :
    s i ≫ (complexTrinionGeometricFibreIso q L y).hom = complexTrinionProjectiveMarks L i := by
  let I := GeneralFibreGlobal.nonzeroFibreIso ℂ L ρ (trinionParameter_nonzero q L y)
  have hCoordinates (j : Fin 3) :
      complexTrinionProjectiveMarks L j ≫ I.inv =
        GeneralMarkedFibre.fieldMark ℂ L ρ (trinionMarkIndex j) := by
    fin_cases j
    · exact zero_coordinate ℂ L ρ (trinionParameter_nonzero q L y)
    · exact infinity_coordinate ℂ L ρ (trinionParameter_nonzero q L y)
    · exact one_coordinate ℂ L ρ (trinionParameter_nonzero q L y)
  change s i ≫ (trinionFibreComparison q L y).hom ≫ I.hom = _
  rw [← Category.assoc, trinionFibreComparison_mark, ← hCoordinates,
    Category.assoc, I.inv_hom_id, Category.comp_id]

/-- The marked isomorphism on the actual Cartesian fibre. -/
def complexTrinionGeometricFibreMarkedIso :
    MarkedFamilyIso p (NonzeroProjectiveLine.lineStructureMorphism L) s
      (complexTrinionProjectiveMarks L) :=
  ⟨complexTrinionGeometricFibreIso q L y, complexTrinionGeometricFibreIso_ground q L y,
    complexTrinionGeometricFibreIso_mark q L y⟩

/-- Fixing the three actual ordered sections makes any geometric
automorphism the identity, over the original field arrow. -/
theorem complexTrinionGeometricAutomorphisms_subsingleton :
    Subsingleton (MarkedFamilyIso p p s s) := by
  let I := trinionFibreComparison q L y
  let t := GeneralFieldFibre.structureMorphism ℂ L ρ
  let m := GeneralMarkedFibre.fieldMark ℂ L ρ
  have hGround : I.hom ≫ t = p := trinionFibreComparison_ground q L y
  have hMark (i : Fin 3) : s i ≫ I.hom = m (trinionMarkIndex i) :=
    trinionFibreComparison_mark q L y i
  have hIso (a : MarkedFamilyIso p p s s) : a.iso = Iso.refl X := by
    let b := I.symm.trans (a.iso.trans I)
    have hb : b.hom ≫ t = t := by
      change (I.inv ≫ a.iso.hom ≫ I.hom) ≫ t = t
      rw [Category.assoc,Category.assoc,hGround,a.hom_over,← hGround,I.inv_hom_id_assoc]
    have hm (i : Fin 3) : m (trinionMarkIndex i) ≫ b.hom = m (trinionMarkIndex i) := by
      change m (trinionMarkIndex i) ≫ I.inv ≫ a.iso.hom ≫ I.hom = _
      rw [← hMark i, Category.assoc, I.hom_inv_id_assoc, ← Category.assoc (s i) a.iso.hom,
        a.marks]
    have hId : b = Iso.refl _ := nonzero_three_marks_rigidity ℂ L ρ
      (trinionParameter_nonzero q L y) b hb (hm 0) (hm 1) (hm 2)
    apply Iso.ext
    calc
      a.iso.hom = I.hom ≫ b.hom ≫ I.inv := by simp [b]
      _ = (Iso.refl X).hom := by
        rw [hId, Iso.refl_hom, Category.id_comp, I.hom_inv_id]
        rfl
  exact ⟨fun a b => MarkedFamilyIso.ext_iso ((hIso a).trans (hIso b).symm)⟩

end Fibres

/-- Actual pointed stable trinion over an arbitrary complex base scheme. -/
def complexTrinionStableFamily {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ)) :
    StableMarkedCurveFamily S 0 3 where
  prestable := complexTrinionPrestableFamily q
  stable L _ _ y := by
    let := complexTrinionGeometricAutomorphisms_subsingleton q L y
    infer_instance

end WP.AlgebraicGeometry.MarkedCurves
