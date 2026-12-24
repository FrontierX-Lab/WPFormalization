import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFieldPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterAlgebraicPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLocalChartPointLimit

/-! Realizing generic points on the affine chart and detecting equality of sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R S : Type} [CommRing R] [CommRing S] {W X : Scheme.{0}}

variable {I : Type} (l : Ultrafilter I) (p : W ⟶ pt ℂ)


theorem coordinates_finite [IsAffine W] [LocallyOfFiniteType p] :
    let _ := (complexGroundScalar p).toAlgebra
    Algebra.FiniteType ℂ Γ(W, ⊤) :=
  RingHom.FiniteType.comp (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) p
    inferInstance) (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective)

def sample (a : I → Point W) : Γ(W, ⊤) →+* FieldOf l :=
  (Germ.coeRingHom (l : Filter I)).comp (RingHom.pi fun i => complexPointEval (a i))

theorem sample_comp (a : I → Point W) (f : W ⟶ X) :
    sample l (fun i => a i ≫ f) = (sample l a).comp f.appTop.hom := by
  apply RingHom.ext
  intro r
  change ((fun i => complexPointEval (a i ≫ f) r) : FieldOf l) = _
  simp only [← eval_comp]
  rfl

variable [IsAffine W]

def generic (a : I → Rational p) : pt (FieldOf l) ⟶ W :=
  write (sample l (fun i => (a i).val))

theorem generic_ground (a : I → Rational p) :
    generic l p a ≫ p = Spec.algebraMap ℂ (FieldOf l) := by
  apply (over_iff _ _ _).mpr
  rw [generic, read_write]
  refine RingHom.ext fun z => Germ.coe_eq.mpr ?_
  exact Eventually.of_forall fun i => complexPointEval_scalar (a i).property z

variable [LocallyOfFiniteType p]

theorem represent (x : pt (FieldOf l) ⟶ W) (hx : x ≫ p = Spec.algebraMap ℂ (FieldOf l)) :
    ∃ a : I → Rational p, sample l (fun i => (a i).val) = read x := by
  let _ := (complexGroundScalar p).toAlgebra
  have : Algebra.FiniteType ℂ Γ(W, ⊤) := coordinates_finite p
  let f : Γ(W, ⊤) →ₐ[ℂ] FieldOf l :=
    ⟨read x, fun z => DFunLike.congr_fun ((over_iff _ _ _).mp hx) z⟩
  obtain ⟨b,hb⟩ := realize l f
  have he (i) : write (b i).toRingHom ≫ p = 𝟙 _ := by
    rw [← Spec.map_id, ← CommRingCat.ofHom_id, over_iff, read_write]
    exact RingHom.ext fun z => (b i).commutes z
  refine ⟨fun i => ⟨_,he i⟩, RingHom.ext fun r => ?_⟩
  refine Eq.trans (Germ.coe_eq.mpr ?_) (hb r)
  apply Eventually.of_forall
  intro i
  exact DFunLike.congr_fun (read_write (W := W) (b i).toRingHom) r

theorem sample_injective (a b : I → Rational p)
    (h : sample l (fun i => (a i).val) = sample l (fun i => (b i).val)) :
    a =ᶠ[(l : Filter I)] b := by
  let _ := (complexGroundScalar p).toAlgebra
  have : Algebra.FiniteType ℂ Γ(W, ⊤) := coordinates_finite p
  let e (s : Rational p) : Γ(W, ⊤) →ₐ[ℂ] ℂ :=
    ⟨complexPointEval s.val, complexPointEval_scalar s.property⟩
  have he := eventual_eq l (e ∘ a) (e ∘ b) (fun r => DFunLike.congr_fun h r)
  filter_upwards [he] with i hi
  exact Subtype.ext (eval_injective (congrArg AlgHom.toRingHom hi))


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
