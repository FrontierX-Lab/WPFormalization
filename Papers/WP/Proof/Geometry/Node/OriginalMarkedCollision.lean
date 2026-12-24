import Papers.WP.Proof.Geometry.Node.MarkedFibreThreePointConsumers
import Mathlib.RingTheory.Polynomial.Quotient

/-! Exact collisions of the original sections, retaining the actual Z-chart and ground. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.OriginalMarkedCartier
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveSmoothingSections ProjectiveNodeComponents
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber

variable (K : Type*) [Field K]

theorem collision_minors_ideal :
    Ideal.span ({X ^ 2 - 1, X - 1, 1 - X} : Set (Polynomial K)) = Ideal.span {X - 1} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    rcases hp with rfl | rfl | rfl | hp
    · exact Ideal.mem_span_singleton.mpr ⟨X + 1, by ring⟩
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩
  · exact Ideal.span_mono (by intro p hp; simp only [Set.mem_singleton_iff] at hp; simp [hp])

def evaluationOne : Polynomial K →+* K := Polynomial.evalRingHom 1

theorem moving_evaluationOne :
    (evaluationOne K).comp (movingPlaneMap K false).toRingHom =
      (evaluationOne K).comp (movingPlaneMap K true).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp [evaluationOne, movingPlaneMap]
    · simp [evaluationOne, movingPlaneMap]
  · simp [evaluationOne, movingPlaneMap]

theorem moving_affine_pushout :
    IsPushout (CommRingCat.ofHom (movingPlaneMap K false).toRingHom)
      (CommRingCat.ofHom (movingPlaneMap K true).toRingHom)
      (CommRingCat.ofHom (evaluationOne K)) (CommRingCat.ofHom (evaluationOne K)) := by
  have w : CommRingCat.ofHom (movingPlaneMap K false).toRingHom ≫
      CommRingCat.ofHom (evaluationOne K) =
      CommRingCat.ofHom (movingPlaneMap K true).toRingHom ≫
        CommRingCat.ofHom (evaluationOne K) := congrArg CommRingCat.ofHom (moving_evaluationOne K)
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (s.inl.hom.comp Polynomial.C)) ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp [evaluationOne]
    · have h := ConcreteCategory.congr_hom s.condition (NodeAlgebra.innerX K)
      change s.inl (movingPlaneMap K false (NodeAlgebra.innerX K)) =
        s.inr (movingPlaneMap K true (NodeAlgebra.innerX K)) at h
      simp only [movingPlaneMap_x, Bool.false_eq_true, ↓reduceIte, map_one] at h
      simpa [evaluationOne] using h.symm
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      have h := ConcreteCategory.congr_hom s.condition (C (C a))
      simpa [evaluationOne, movingPlaneMap] using h
    · have h := ConcreteCategory.congr_hom s.condition (NodeAlgebra.outerY K)
      change s.inl (movingPlaneMap K false (NodeAlgebra.outerY K)) =
        s.inr (movingPlaneMap K true (NodeAlgebra.outerY K)) at h
      simp only [movingPlaneMap_y, Bool.false_eq_true, ↓reduceIte, map_one] at h
      simpa [evaluationOne] using h
  · intro s m hl _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h := ConcreteCategory.congr_hom hl (C a)
    simpa [evaluationOne] using h

def collisionPoint : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (evaluationOne K))

theorem moving_affine_pullback :
    IsPullback (collisionPoint K) (collisionPoint K)
      (Spec.map (CommRingCat.ofHom (movingPlaneMap K false).toRingHom))
      (Spec.map (CommRingCat.ofHom (movingPlaneMap K true).toRingHom)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (moving_affine_pushout K)

theorem original_moving_pullback :
    IsPullback (collisionPoint K) (collisionPoint K)
      (movingSection K false) (movingSection K true) := by
  let h := moving_affine_pullback K
  have hi := PullbackCone.isLimitOfCompMono _ _ (ProjectiveZeroFiber.familyZEmbedding K)
    h.cone h.isLimit
  have hh := IsPullback.of_isLimit hi
  change IsPullback (collisionPoint K) (collisionPoint K)
    (Spec.map (CommRingCat.ofHom (movingPlaneMap K false).toRingHom) ≫
      ProjectiveZeroFiber.familyZEmbedding K)
    (Spec.map (CommRingCat.ofHom (movingPlaneMap K true).toRingHom) ≫
      ProjectiveZeroFiber.familyZEmbedding K) at hh
  exact hh

def originalMovingIntersectionIso :
    pullback (movingSection K false) (movingSection K true) ≅ Spec (CommRingCat.of K) :=
  (original_moving_pullback K).isoPullback.symm

@[reassoc] theorem originalMovingIntersectionIso_inv_fst :
    (originalMovingIntersectionIso K).inv ≫ pullback.fst _ _ = collisionPoint K :=
  (original_moving_pullback K).isoPullback_hom_fst

@[reassoc] theorem originalMovingIntersectionIso_inv_snd :
    (originalMovingIntersectionIso K).inv ≫ pullback.snd _ _ = collisionPoint K :=
  (original_moving_pullback K).isoPullback_hom_snd

def collisionQuotientIso :
    Spec (CommRingCat.of (Polynomial K ⧸ Ideal.span ({X - C 1} : Set (Polynomial K)))) ≅
      Spec (CommRingCat.of K) :=
  Scheme.Spec.mapIso (Polynomial.quotientSpanXSubCAlgEquiv (1 : K)).symm.toCommRingCatIso.op

def originalMovingIntersectionQuotientIso :
    pullback (movingSection K false) (movingSection K true) ≅
      Spec (CommRingCat.of (Polynomial K ⧸ Ideal.span ({X - C 1} : Set (Polynomial K)))) :=
  originalMovingIntersectionIso K ≪≫ (collisionQuotientIso K).symm

open ProjectiveLineSpecialPoints NonzeroProjectiveLine

variable (c : K) (hc : c ≠ 0)

def reciprocalLaurent : LaurentPolynomial K →+* K :=
  LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 c hc)

theorem reciprocalLaurent_overlap :
    (reciprocalLaurent K c hc).comp (overlapRingMap K c hc false) =
      (Polynomial.aeval c⁻¹ : Polynomial K →ₐ[K] K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change reciprocalLaurent K c hc (overlapRingMap K c hc false (C a)) = _
    rw [overlapRingMap_C]
    simp [reciprocalLaurent]
  · rw [RingHom.comp_apply, overlapRingMap_X_false]
    simp [reciprocalLaurent]

theorem reciprocalLaurent_plane :
    (reciprocalLaurent K c hc).comp (NodeFibreAt.planeLaurentHom K c hc).toRingHom =
      (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom.comp
        (movingPlaneMap K false).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change reciprocalLaurent K c hc (NodeFibreAt.planeLaurentHom K c hc (algebraMap K _ a)) =
        Polynomial.aeval c (movingPlaneMap K false (algebraMap K _ a))
      simp only [AlgHom.commutes]
      simp [reciprocalLaurent]
    · change reciprocalLaurent K c hc (NodeFibreAt.planeLaurentHom K c hc
        (NodeAlgebra.innerX K)) = Polynomial.aeval c (movingPlaneMap K false (NodeAlgebra.innerX K))
      rw [NodeFibreAt.planeLaurentHom_x, movingPlaneMap_x]
      simp [reciprocalLaurent]
  · change reciprocalLaurent K c hc (NodeFibreAt.planeLaurentHom K c hc
      (NodeAlgebra.outerY K)) = Polynomial.aeval c (movingPlaneMap K false (NodeAlgebra.outerY K))
    rw [NodeFibreAt.planeLaurentHom_y, movingPlaneMap_y]
    simp [reciprocalLaurent, hc]

theorem scalar_fourth_coordinate : affinePoint K c⁻¹ ≫ (NonzeroProjectiveLine.fibreIso K c hc).inv =
    GeneralMarkedFibre.scalarMark K c 2 := by
  have hp : Spec.map (CommRingCat.ofHom (reciprocalLaurent K c hc)) ≫
      laurentToPolynomial K c hc false =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval c⁻¹ : Polynomial K →ₐ[K] K).toRingHom) := by
    rw [← overlapRingMap_Spec, ← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom (reciprocalLaurent_overlap K c hc))
  have hl : affinePoint K c⁻¹ ≫ (NonzeroProjectiveLine.fibreIso K c hc).inv =
      Spec.map (CommRingCat.ofHom (reciprocalLaurent K c hc)) ≫ laurentChart K c hc := by
    change (Spec.map _ ≫ linePolynomialChart K false) ≫ lineToFibre K c hc = _
    rw [Category.assoc, linePolynomialChart_lineToFibre]
    change Spec.map _ ≫ polynomialChart K c false = _
    rw [← hp, Category.assoc, laurentToPolynomial_chart]
  rw [hl]
  apply pullback.hom_ext
  · change (_ ≫ laurentChart K c hc) ≫ ProjectiveScalarFibre.toTotal K c =
      GeneralMarkedFibre.scalarMark K c 2 ≫ ProjectiveScalarFibre.toTotal K c
    rw [Category.assoc, laurentChart_total, GeneralMarkedFibre.scalarMark_total]
    change Spec.map _ ≫ Spec.map _ ≫ ProjectiveZeroFiber.familyZEmbedding K =
      Spec.map _ ≫ Spec.map _ ≫ ProjectiveZeroFiber.familyZEmbedding K
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact congrArg CommRingCat.ofHom (reciprocalLaurent_plane K c hc)
  · change (_ ≫ laurentChart K c hc) ≫ ProjectiveScalarFibre.structureMorphism K c =
      GeneralMarkedFibre.scalarMark K c 2 ≫ ProjectiveScalarFibre.structureMorphism K c
    rw [Category.assoc, laurentChart_ground, GeneralMarkedFibre.scalarMark_ground, ← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)) ≫
        CommRingCat.ofHom (reciprocalLaurent K c hc) = 𝟙 (CommRingCat.of K) := by
      ext a
      exact LaurentPolynomial.eval₂_C (RingHom.id K) (Units.mk0 c hc) a
    rw [h, Spec.map_id]

universe u
variable (L : Type u) (K' : Type u) [Field L] [Field K'] (ρ : Polynomial K' →+* L)

theorem field_fourth_coordinate (hc : GeneralFieldFibre.scalarValue K' L ρ ≠ 0) :
    affinePoint L (GeneralFieldFibre.scalarValue K' L ρ)⁻¹ ≫
      (GeneralFibreGlobal.nonzeroFibreIso K' L ρ hc).inv =
        GeneralMarkedFibre.fieldMark K' L ρ 2 := by
  apply (cancel_mono (GeneralFibreGlobal.fibreIso K' L ρ).hom).mp
  simp only [GeneralFibreGlobal.nonzeroFibreIso, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, GeneralMarkedFibre.fieldMark_fibreIso]
  exact scalar_fourth_coordinate L _ hc

theorem scalar_marks_collide_one :
    GeneralMarkedFibre.scalarMark K 1 2 = GeneralMarkedFibre.scalarMark K 1 3 := by
  apply pullback.hom_ext
  · change GeneralMarkedFibre.scalarMark K 1 2 ≫ ProjectiveScalarFibre.toTotal K 1 =
      GeneralMarkedFibre.scalarMark K 1 3 ≫ ProjectiveScalarFibre.toTotal K 1
    rw [GeneralMarkedFibre.scalarMark_total, GeneralMarkedFibre.scalarMark_total]
    change collisionPoint K ≫ movingSection K false = collisionPoint K ≫ movingSection K true
    exact (original_moving_pullback K).w
  · change GeneralMarkedFibre.scalarMark K 1 2 ≫ ProjectiveScalarFibre.structureMorphism K 1 =
      GeneralMarkedFibre.scalarMark K 1 3 ≫ ProjectiveScalarFibre.structureMorphism K 1
    rw [GeneralMarkedFibre.scalarMark_ground, GeneralMarkedFibre.scalarMark_ground]

theorem field_marks_collide_iff : GeneralMarkedFibre.fieldMark K' L ρ 2 =
    GeneralMarkedFibre.fieldMark K' L ρ 3 ↔ GeneralFieldFibre.scalarValue K' L ρ = 1 := by
  constructor
  · intro he
    by_contra hn
    have hd := GeneralMarkedFibre.fieldMarks_disjoint K' L ρ hn 2 3 (by decide)
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
    exact Set.disjoint_left.mp hd ⟨x, rfl⟩ ⟨x, congrArg (fun f => f x) he.symm⟩
  · intro hc
    apply (cancel_mono (GeneralFibreGlobal.fibreIso K' L ρ).hom).mp
    rw [GeneralMarkedFibre.fieldMark_fibreIso, GeneralMarkedFibre.fieldMark_fibreIso, hc]
    exact scalar_marks_collide_one L

theorem field_marks_pairwise_disjoint_iff :
    (Pairwise fun i j : Fin 4 => Disjoint
      (Set.range (GeneralMarkedFibre.fieldMark K' L ρ i))
      (Set.range (GeneralMarkedFibre.fieldMark K' L ρ j))) ↔
        GeneralFieldFibre.scalarValue K' L ρ ≠ 1 := by
  constructor
  · intro hd he
    have hm := (field_marks_collide_iff L K' ρ).mpr he
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
    exact Set.disjoint_left.mp (hd (by decide : (2 : Fin 4) ≠ 3))
      ⟨x, rfl⟩ ⟨x, congrArg (fun f => f x) hm.symm⟩
  · intro hc i j hij
    exact GeneralMarkedFibre.fieldMarks_disjoint K' L ρ hc i j hij

variable (M : Type u) [Field M] (σ : L →+* M)

set_option maxHeartbeats 1000000 in
-- Elaborating the two nested literal pullbacks requires more than the default budget.
def fieldBaseChangeMap : GeneralFieldFibre.Fibre K' M (σ.comp ρ) ⟶
    GeneralFieldFibre.Fibre K' L ρ :=
  pullback.lift (GeneralFieldFibre.toTotal K' M (σ.comp ρ))
    (GeneralFieldFibre.structureMorphism K' M (σ.comp ρ) ≫ Spec.map (CommRingCat.ofHom σ)) (by
      rw [GeneralFieldFibre.base_square, Category.assoc]
      change GeneralFieldFibre.structureMorphism K' M (σ.comp ρ) ≫
        Spec.map (CommRingCat.ofHom (σ.comp ρ)) =
        GeneralFieldFibre.structureMorphism K' M (σ.comp ρ) ≫
          Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom ρ)
      rw [← Spec.map_comp]
      rfl)

@[reassoc] theorem fieldBaseChangeMap_total :
    fieldBaseChangeMap L K' ρ M σ ≫ GeneralFieldFibre.toTotal K' L ρ =
      GeneralFieldFibre.toTotal K' M (σ.comp ρ) := pullback.lift_fst _ _ _

@[reassoc] theorem fieldBaseChangeMap_ground :
    fieldBaseChangeMap L K' ρ M σ ≫ GeneralFieldFibre.structureMorphism K' L ρ =
      GeneralFieldFibre.structureMorphism K' M (σ.comp ρ) ≫ Spec.map (CommRingCat.ofHom σ) :=
  pullback.lift_snd _ _ _

theorem fieldBaseChangeMap_marks (i : Fin 4) :
    GeneralMarkedFibre.fieldMark K' M (σ.comp ρ) i ≫ fieldBaseChangeMap L K' ρ M σ =
      Spec.map (CommRingCat.ofHom σ) ≫ GeneralMarkedFibre.fieldMark K' L ρ i := by
  apply pullback.hom_ext
  · change (GeneralMarkedFibre.fieldMark K' M (σ.comp ρ) i ≫
      fieldBaseChangeMap L K' ρ M σ) ≫ GeneralFieldFibre.toTotal K' L ρ =
        (Spec.map (CommRingCat.ofHom σ) ≫ GeneralMarkedFibre.fieldMark K' L ρ i) ≫
          GeneralFieldFibre.toTotal K' L ρ
    rw [Category.assoc, fieldBaseChangeMap_total, GeneralMarkedFibre.fieldMark_total,
      Category.assoc, GeneralMarkedFibre.fieldMark_total]
    have he : GeneralFieldFibre.fieldPoint K' M (σ.comp ρ) =
        Spec.map (CommRingCat.ofHom σ) ≫ GeneralFieldFibre.fieldPoint K' L ρ :=
      Spec.map_comp (CommRingCat.ofHom ρ) (CommRingCat.ofHom σ)
    rw [he, Category.assoc]
  · change (GeneralMarkedFibre.fieldMark K' M (σ.comp ρ) i ≫
      fieldBaseChangeMap L K' ρ M σ) ≫ GeneralFieldFibre.structureMorphism K' L ρ =
        (Spec.map (CommRingCat.ofHom σ) ≫ GeneralMarkedFibre.fieldMark K' L ρ i) ≫
          GeneralFieldFibre.structureMorphism K' L ρ
    rw [Category.assoc, fieldBaseChangeMap_ground, GeneralMarkedFibre.fieldMark_ground_assoc,
      Category.assoc, GeneralMarkedFibre.fieldMark_ground, Category.comp_id]

theorem fieldBaseChangeMap_isPullback :
    IsPullback (fieldBaseChangeMap L K' ρ M σ)
      (GeneralFieldFibre.structureMorphism K' M (σ.comp ρ))
      (GeneralFieldFibre.structureMorphism K' L ρ) (Spec.map (CommRingCat.ofHom σ)) := by
  have hbig := (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K')
    (GeneralFieldFibre.fieldPoint K' L ρ))
  apply IsPullback.of_right ?_ (fieldBaseChangeMap_ground L K' ρ M σ) hbig
  change IsPullback (fieldBaseChangeMap L K' ρ M σ ≫ GeneralFieldFibre.toTotal K' L ρ)
    (GeneralFieldFibre.structureMorphism K' M (σ.comp ρ)) _ _
  rw [fieldBaseChangeMap_total]
  change IsPullback (GeneralFieldFibre.toTotal K' M (σ.comp ρ))
    (GeneralFieldFibre.structureMorphism K' M (σ.comp ρ)) _
      (Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom ρ))
  rw [← Spec.map_comp]
  exact IsPullback.of_hasPullback _ _

end WP.Geometry.OriginalMarkedCartier
