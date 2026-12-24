import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCechChartRanges
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero

/-! Comparison of the actual projective-chart restrictions with the original section sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R)

private abbrev X := projectiveCurve R A B
private abbrev q := toBase R A B
private abbrev G := grading R A B

private def homogeneousGround (s : CoordinateRing R A B) : R →+* Away (G R A B) s :=
  (fromZeroRingHom (G R A B) _).comp (algebraMap R (G R A B 0))

private theorem awayι_ground {s : CoordinateRing R A B} {n : ℕ}
    (hs : s ∈ G R A B n) (hn : 0 < n) :
    Proj.awayι (G R A B) s hs hn ≫ q R A B = Spec.map (CommRingCat.ofHom (homogeneousGround R A
      B s)) := by
  unfold q
  rw [toBase, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private theorem awayToSection_ground {s : CoordinateRing R A B} {n : ℕ}
    (hs : s ∈ G R A B n) (hn : 0 < n) :
    CommRingCat.ofHom (homogeneousGround R A B s) ≫ Proj.awayToSection (G R A B) s =
      affineGroundConstants (q R A B) (Proj.basicOpen (G R A B) s) := by
  let V := Proj.basicOpen (G R A B) s
  let e := Proj.basicOpenIsoSpec (G R A B) s hs hn
  let c := CommRingCat.ofHom (homogeneousGround R A B s)
  have hι : V.ι ≫ q R A B = e.hom ≫ Spec.map c := by
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact awayι_ground R A B hs hn
  have htop : V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hlocal : affineGroundConstants (q R A B) V ≫ V.topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (V.ι ≫ q R A B).appTop := by
    rw [affineGroundConstants, Category.assoc, ← htop, Scheme.Hom.appLE_comp_appLE]
    rfl
  apply (cancel_mono V.topIso.inv).mp
  rw [hlocal, hι, Scheme.Hom.comp_appTop, ← Category.assoc]
  have hc : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map c).appTop =
      c ≫ (Scheme.ΓSpecIso (CommRingCat.of (Away (G R A B) s))).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of (Away (G R A B) s))).hom).mp
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hc, Category.assoc]
  change c ≫ Proj.awayToSection (G R A B) s ≫ V.topIso.inv =
    c ≫ (Scheme.ΓSpecIso (CommRingCat.of (Away (G R A B) s))).inv ≫ (Proj.basicOpenToSpec (G R
      A B) s).app ⊤
  rw [Proj.basicOpenToSpec_app_top, Iso.inv_hom_id_assoc]

private abbrev originalUnit := SheafOfModules.unit (X R A B).ringCatSheaf
private abbrev F := (affineGroundModuleSheafFunctor (q R A B)).obj (originalUnit R A B)
private abbrev sections (V : (X R A B).Opens) := (F R A B).obj.obj (op V)

private def homogeneousSectionEquiv {s : CoordinateRing R A B} {n : ℕ}
    (hs : s ∈ G R A B n) (hn : 0 < n) :
    letI : Algebra R (Away (G R A B) s) := (homogeneousGround R A B s).toAlgebra
    Away (G R A B) s ≃ₗ[R] sections R A B (Proj.basicOpen (G R A B) s) := by
  letI : Algebra R (Away (G R A B) s) := (homogeneousGround R A B s).toAlgebra
  let V := Proj.basicOpen (G R A B) s
  let E := Proj.basicOpenIsoAway (G R A B) s hs hn
  let d := Proj.awayToSection (G R A B) s
  let mapSections : Away (G R A B) s →ₗ[R] sections R A B V := {
    toFun := fun a => d a
    map_add' := fun a b => map_add d.hom a b
    map_smul' := fun r a => by
      have hScalar := affineGroundModuleSheafFunctor_smul (q R A B) (originalUnit R A B) V
        r (show sections R A B V from d a)
      rw [RingHom.id_apply, hScalar]
      change d ((homogeneousGround R A B s) r * a) =
        (affineGroundConstants (q R A B) V r) * d a
      rw [map_mul]
      exact congrArg (fun α : CommRingCat.of R ⟶ Γ(X R A B, V) => α r * d a)
        (awayToSection_ground R A B hs hn) }
  exact LinearEquiv.ofBijective mapSections (ConcreteCategory.bijective_of_isIso E.hom)

private theorem homogeneousSectionEquiv_apply {s : CoordinateRing R A B} {n : ℕ}
    (hs : s ∈ G R A B n) (hn : 0 < n) (a : Away (G R A B) s) :
    homogeneousSectionEquiv R A B hs hn a =
      (show sections R A B (Proj.basicOpen (G R A B) s) from Proj.awayToSection (G R A B) s a) :=
  rfl

private def coveredChart (i : Bool) : (X R A B).Opens :=
  chartOpen R A B (if i then 2 else 1)

private theorem coveredChart_affine (i : Bool) : IsAffineOpen (coveredChart R A B i) := by
  exact Proj.isAffineOpen_basicOpen (G R A B) _
    (variableClass_degree_one R A B (if i then 2 else 1)) Nat.zero_lt_one

private theorem coveredChart_fin_cover : (⨆ i : Fin 2, coveredChart R A B (decide (i = 1))) = ⊤
  := by
  have h : (⨆ i : Bool, coveredChart R A B i) = ⊤ := by
    simpa [iSup_bool_eq, coveredChart, sup_comm] using markAndAffineCharts_cover R A B
  apply top_unique
  intro z _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top z)
  cases i
  · exact Opens.mem_iSup.mpr ⟨0, hi⟩
  · exact Opens.mem_iSup.mpr ⟨1, hi⟩

private theorem originalUnit_quasicoherent : (originalUnit R A B).IsQuasicoherent := by
  let e : SheafOfModules.free (R := (X R A B).ringCatSheaf) PUnit ≅ originalUnit R A B :=
    coproductUniqueIso (fun _ : PUnit ↦ originalUnit R A B)
  exact (SheafOfModules.isQuasicoherent (X R A B).ringCatSheaf).prop_of_iso e inferInstance

/-- The actual quotient of overlap sections computes native degree-one cohomology. -/
def cubicSectionCechQuotientEquivNativeH1 :
    (sections R A B (coveredChart R A B false ⊓ coveredChart R A B true) ⧸
      LinearMap.range (actualTwoOpenDifference (F R A B) (coveredChart R A B))) ≃ₗ[R]
    actualNativeAffineModuleCohomology (q R A B) (originalUnit R A B) 1 := by
  letI := originalUnit_quasicoherent R A B
  exact (actualTwoOpenCechQuotientEquivH1 (F R A B) (coveredChart R A B)).trans
    (actualAffineModuleCechH1LinearEquivNative (q R A B) (originalUnit R A B)
      (fun i : Fin 2 => coveredChart R A B (decide (i = 1)))
      (fun i => coveredChart_affine R A B _) (coveredChart_fin_cover R A B))

private def affineSectionsEquiv : AffineOverYRing R A B ≃ₗ[R] sections R A B (coveredChart R A
  B true) := by
  letI : Algebra R (chartRing R A B 2) := (chartGround R A B 2).toAlgebra
  let e : chartRing R A B 2 ≃ₐ[R] AffineOverYRing R A B :=
    { __ := affineOverYEquiv R A B, commutes' := affineOverYEquiv_ground R A B }
  exact e.symm.toLinearEquiv.trans
    (homogeneousSectionEquiv R A B (variableClass_degree_one R A B 2) Nat.zero_lt_one)

private def markedSectionsEquiv : yChartAlgebra A B ≃ₗ[R] sections R A B (coveredChart R A B
  false) := by
  letI : Algebra R (chartRing R A B 1) := (chartGround R A B 1).toAlgebra
  let e : chartRing R A B 1 ≃ₐ[R] yChartAlgebra A B :=
    { __ := yChartEquiv R A B, commutes' := yChartEquiv_ground R A B }
  exact e.symm.toLinearEquiv.trans
    (homogeneousSectionEquiv R A B (variableClass_degree_one R A B 1) Nat.zero_lt_one)

private abbrev overlap := markAffineOverlapElement R A B

private theorem overlap_degree : overlap R A B ∈ G R A B (1 + 1) :=
  SetLike.mul_mem_graded (variableClass_degree_one R A B 1) (variableClass_degree_one R A B 2)

private theorem overlap_basicOpen_eq : Proj.basicOpen (G R A B) (overlap R A B) =
    coveredChart R A B false ⊓ coveredChart R A B true :=
  Proj.basicOpen_mul _ _ _

private theorem overlapLaurentEquiv_ground (r : R) :
    cechOverlapLaurentEquiv R A B (homogeneousGround R A B (overlap R A B) r) =
      algebraMap R (OverlapLaurentRing R A B) r := by
  have he : affineIntoMarkOverlap R A B (chartGround R A B 2 r) = homogeneousGround R A B
    (overlap R A B) r := by
    unfold affineIntoMarkOverlap chartGround homogeneousGround
    simp only [RingHom.comp_apply, awayMap_fromZeroRingHom]
  exact he ▸ cechOverlapLaurentEquiv_ground R A B r

private def overlapSectionsEquiv : OverlapLaurentRing R A B ≃ₗ[R]
    sections R A B (coveredChart R A B false ⊓ coveredChart R A B true) := by
  letI : Algebra R (markAffineOverlapRing R A B) := (homogeneousGround R A B (overlap R A
    B)).toAlgebra
  let e : markAffineOverlapRing R A B ≃ₐ[R] OverlapLaurentRing R A B :=
    { __ := cechOverlapLaurentEquiv R A B, commutes' := overlapLaurentEquiv_ground R A B }
  let shift := ((F R A B).obj.mapIso (eqToIso (overlap_basicOpen_eq R A B).symm).op).toLinearEquiv
  exact e.symm.toLinearEquiv.trans
    ((homogeneousSectionEquiv R A B (overlap_degree R A B) (by decide)).trans shift)

private theorem orderedOverlapSections_restrict (j k : Fin 3)
    (hj : overlap R A B = variableClass R A B j * variableClass R A B k)
    (hle : coveredChart R A B false ⊓ coveredChart R A B true ≤ chartOpen R A B j) (a :
      chartRing R A B j) :
    ((F R A B).obj.mapIso (eqToIso (overlap_basicOpen_eq R A B).symm).op).toLinearEquiv
      (homogeneousSectionEquiv R A B (overlap_degree R A B) (by decide)
        (awayMap (G R A B) (variableClass_degree_one R A B k) hj a)) =
    (F R A B).obj.map (homOfLE hle).op
      (homogeneousSectionEquiv R A B (variableClass_degree_one R A B j) Nat.zero_lt_one a) := by
  let shift := (eqToHom (overlap_basicOpen_eq R A B).symm).op
  let h := Proj.basicOpen_mono (G R A B) _ _ ⟨_, hj⟩
  simp only [CategoryTheory.Iso.toLinearEquiv_apply, Functor.mapIso_hom,
    homogeneousSectionEquiv_apply]
  change (X R A B).presheaf.map shift
      (Proj.awayToSection (G R A B) (overlap R A B) (awayMap (G R A B)
        (variableClass_degree_one R A B k) hj a)) =
    (X R A B).presheaf.map (homOfLE hle).op (Proj.awayToSection (G R A B) (variableClass R A B j) a)
  have he := congrArg (fun f : CommRingCat.of (chartRing R A B j) ⟶
      Γ(X R A B, Proj.basicOpen (G R A B) (overlap R A B)) => f a)
    (Proj.awayMap_awayToSection (G R A B) (variableClass_degree_one R A B k) hj)
  change Proj.awayToSection (G R A B) (overlap R A B)
      (awayMap (G R A B) (variableClass_degree_one R A B k) hj a) =
    (X R A B).presheaf.map (homOfLE h).op (Proj.awayToSection (G R A B) (variableClass R A B j)
      a) at he
  rw [he, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem affineSectionsEquiv_restrict [Nontrivial R] (a : AffineOverYRing R A B) :
    overlapSectionsEquiv R A B (affineMonicRestriction R A B a) =
      (F R A B).obj.map (homOfLE inf_le_right).op (affineSectionsEquiv R A B a) := by
  unfold overlapSectionsEquiv affineSectionsEquiv affineMonicRestriction
  simp only [LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
  change ((F R A B).obj.mapIso (eqToIso (overlap_basicOpen_eq R A B).symm).op).toLinearEquiv
      (homogeneousSectionEquiv R A B (overlap_degree R A B) (by decide)
        ((cechOverlapLaurentEquiv R A B).symm (cechOverlapLaurentEquiv R A B
          (affineIntoMarkOverlap R A B ((affineOverYEquiv R A B).symm a))))) = _
  rw [RingEquiv.symm_apply_apply]
  exact orderedOverlapSections_restrict R A B 2 1 (mul_comm _ _) inf_le_right _

private theorem markedSectionsEquiv_restrict [Nontrivial R] (a : yChartAlgebra A B) :
    overlapSectionsEquiv R A B (markedMonicRestriction R A B a) =
      (F R A B).obj.map (homOfLE inf_le_left).op (markedSectionsEquiv R A B a) := by
  unfold overlapSectionsEquiv markedSectionsEquiv markedMonicRestriction
  simp only [LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
  change ((F R A B).obj.mapIso (eqToIso (overlap_basicOpen_eq R A B).symm).op).toLinearEquiv
      (homogeneousSectionEquiv R A B (overlap_degree R A B) (by decide)
        ((cechOverlapLaurentEquiv R A B).symm (cechOverlapLaurentEquiv R A B
          (markIntoAffineOverlap R A B ((yChartEquiv R A B).symm a))))) = _
  rw [RingEquiv.symm_apply_apply]
  exact orderedOverlapSections_restrict R A B 1 2 rfl inf_le_left _

variable [Nontrivial R]

private def zeroCochainSectionsEquiv : (AffineOverYRing R A B × yChartAlgebra A B) ≃ₗ[R]
    (sections R A B (coveredChart R A B false) ×
      sections R A B (coveredChart R A B true)) :=
  (LinearEquiv.prodComm R _ _).trans ((markedSectionsEquiv R A B).prodCongr
    (affineSectionsEquiv R A B))

private def overlapCoefficientSectionsEquiv : CechLaurentCoefficients R ≃ₗ[R]
    sections R A B (coveredChart R A B false ⊓ coveredChart R A B true) :=
  (overlapLaurentMonomialBasis R A B).repr.symm.trans (overlapSectionsEquiv R A B)

set_option maxRecDepth 1024 in
-- Expose both original section restrictions through their coefficient bases.
private theorem cubicSections_differential (ab : AffineOverYRing R A B × yChartAlgebra A B) :
    overlapCoefficientSectionsEquiv R A B (shortCubicCechDifference R A B ab) =
      actualTwoOpenDifference (F R A B) (coveredChart R A B) (zeroCochainSectionsEquiv R A B
        ab) := by
  rcases ab with ⟨a, b⟩
  rw [shortCubicCechDifference, LinearMap.coprod_apply, LinearMap.neg_apply, map_add, map_neg,
    ← sub_eq_add_neg]
  change overlapSectionsEquiv R A B ((overlapLaurentMonomialBasis R A B).repr.symm
      ((overlapLaurentMonomialBasis R A B).repr (affineMonicRestriction R A B a))) -
    overlapSectionsEquiv R A B ((overlapLaurentMonomialBasis R A B).repr.symm
      ((overlapLaurentMonomialBasis R A B).repr (markedMonicRestriction R A B b))) =
    (F R A B).obj.map (homOfLE inf_le_right).op (affineSectionsEquiv R A B a) -
      (F R A B).obj.map (homOfLE inf_le_left).op (markedSectionsEquiv R A B b)
  simp only [LinearEquiv.symm_apply_apply, affineSectionsEquiv_restrict,
    markedSectionsEquiv_restrict]

private theorem cubicSections_range :
    (shortCubicCechDifference R A B).range.map (overlapCoefficientSectionsEquiv R A B).toLinearMap =
      (actualTwoOpenDifference (F R A B) (coveredChart R A B)).range := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨zeroCochainSectionsEquiv R A B a, (cubicSections_differential R A B a).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := (zeroCochainSectionsEquiv R A B).surjective y
    exact ⟨shortCubicCechDifference R A B a, ⟨a, rfl⟩, cubicSections_differential R A B a⟩

/-- The native structure cohomology of the actual short projective cubic
in degree one is the coefficient line given by the Laurent monomial `X²/Y`. -/
def cubicNativeH1EquivCoefficients : actualNativeAffineModuleCohomology (q R A B) (originalUnit
  R A B) 1 ≃ₗ[R] R :=
  (cubicSectionCechQuotientEquivNativeH1 R A B).symm.trans
    ((Submodule.Quotient.equiv _ _ (overlapCoefficientSectionsEquiv R A B) (cubicSections_range
      R A B)).symm.trans
      (shortCubicCechCokernelEquiv R A B))

/-- The actual short cubic over a field has arithmetic genus one. -/
theorem shortCubic_nativeArithmeticGenus (K : Type) [Field K] (a b : K) :
    Module.finrank K (WP.AlgebraicGeometry.CurveGenus.nativeStructureCohomology (toBase K a b)
      1) = 1 := by
  change Module.finrank K (actualNativeAffineModuleCohomology (q K a b) (originalUnit K a b) 1) = 1
  simpa only [Module.finrank_self] using (cubicNativeH1EquivCoefficients K a b).finrank_eq

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
