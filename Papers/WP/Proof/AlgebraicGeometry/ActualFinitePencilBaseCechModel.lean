import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePencilBaseChartSplit

/-! The actual two-open difference splits as an identity and a finite projective map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1.FinitePencil

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R}
  {Y : Scheme.{0}} (f : Y ⟶ Line K R ρ) (M : Y.Modules)

private theorem chartOverlap : U f false ⊓ U f true = W f := by
  unfold U W L P
  rw [← f.preimage_inf, laurentOverlap_range]

private def res (i : Bool) : A f M i →ₗ[R] B f M :=
  ((F f M).obj.map (homOfLE (show W f ≤ U f i by
    rw [← chartOverlap]
    cases i
    · exact inf_le_left
    · exact inf_le_right)).op).hom

private def e : (F f M).obj.obj (op (U f false ⊓ U f true)) ≃ₗ[R] B f M :=
  ((F f M).obj.mapIso (eqToIso (chartOverlap f).symm).op).toLinearEquiv

set_option maxHeartbeats 1050000 in
-- Coordinate the two chart splittings with the sign of the Čech differential.
theorem model [IsFinite f] [Flat f] [LocallyOfFinitePresentation (f ≫ toBase K R ρ)]
    [M.IsQuasicoherent] {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) :
    ∃ (T C D : ModuleCat.{0} R) (d : C →ₗ[R] D)
      (e₀ : (A f M false × A f M true) ≃ₗ[R] T × C)
      (e₁ : (F f M).obj.obj (op (U f false ⊓ U f true)) ≃ₗ[R] T × D),
      Module.Finite R C ∧ Module.Projective R C ∧ Module.Finite R D ∧ Module.Projective R D ∧
      ∀ x, e₁ (actualTwoOpenDifference (F f M) (U f) x) =
        (LinearMap.id.prodMap d) (e₀ x) := by
  let (i : Bool) : Module (Polynomial R) (A f M i) := act f M (polynomialChart K R ρ i)
  let (i : Bool) : IsScalarTower R (Polynomial R) (A f M i) :=
    tower f M (polynomialChart K R ρ i) (polynomialChart_ground K R ρ i)
  let : Module (LaurentPolynomial R) (B f M) := act f M (laurentOverlap ρ)
  let : IsScalarTower R (LaurentPolynomial R) (B f M) := tower f M (laurentOverlap ρ) (by
    rw [laurentOverlap, Category.assoc, polynomialChart_ground, overlap_ground])
  have hs (i : Bool) : Nonempty (ActualLaurentChartSplit i (res f M i)) :=
    split f M O G hO i _ (fun _ => rfl)
  obtain ⟨T,C,D,d,e₀,e₁,hC,hC',hD,hD',he⟩ :=
    actualLaurentSplitChartDifference_finiteProjectiveModel (hs true).some (hs false).some
  refine ⟨T,C,D,d,(LinearEquiv.prodComm R _ _).trans e₀,
    ((e f M).trans (LinearEquiv.neg R)).trans e₁,hC,hC',hD,hD',?_⟩
  rintro ⟨x,y⟩
  have hx : e f M (actualTwoOpenDifference (F f M) (U f) (x,y)) =
      res f M true y - res f M false x := by
    change (F f M).obj.map (eqToHom (chartOverlap f).symm).op
      ((F f M).obj.map (homOfLE inf_le_right).op y -
        (F f M).obj.map (homOfLE inf_le_left).op x) = _
    rw [map_sub]
    congr 1 <;> rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl
  change e₁ (-(e f M (actualTwoOpenDifference (F f M) (U f) (x,y)))) = _
  rw [hx,neg_sub,sub_eq_neg_add]
  exact he (y,x)

end WP.AlgebraicGeometry.ProjectiveH1.FinitePencil
