import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Evaluation and the principal marked ideal on the original Cartesian affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section General

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}

/-- Evaluate the literal original open along the section it contains. -/
def actualMarkedOpenEvaluation (s : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (s.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

/-- Evaluating the original affine ground functions at the marked point recovers the scalars. -/
theorem actualMarkedOpenEvaluation_ground (q : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ q = 𝟙 _) (U : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U) (a : R) :
    actualMarkedOpenEvaluation s U h (affineGroundConstants q U a) = a := by
  have hw : affineGroundConstants q U ≫ s.appLE U ⊤ h ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom = 𝟙 _ := by
    simp only [affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc, hs]
    have hId : Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of R))) ⊤ ⊤ (by simp) = 𝟙 _ :=
      (Scheme.Hom.appLE_eq_app (𝟙 (Spec (CommRingCat.of R)))).trans Scheme.Hom.id_appTop
    rw [hId, Category.id_comp, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom hw a

/-- The evaluation of an original marked section is an algebra map over its own ground. -/
def actualMarkedOpenEvaluationAlgHom (q : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ q = 𝟙 _) (U : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U) :
    letI := (affineGroundConstants q U).hom.toAlgebra
    Γ(X, U) →ₐ[R] R :=
  letI := (affineGroundConstants q U).hom.toAlgebra
  { toRingHom := actualMarkedOpenEvaluation s U h
    commutes' := actualMarkedOpenEvaluation_ground q s hs U h }

/-- A chosen factor through the original open evaluates the same actual sections as the
intrinsic marked evaluation on that open. -/
theorem actualMarkedOpenEvaluation_factorization (s : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U)
    (j : Spec (CommRingCat.of R) ⟶ U.toScheme) (hj : j ≫ U.ι = s) :
    actualMarkedOpenEvaluation s U h =
      (U.topIso.inv ≫ j.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom := by
  have hι : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr
  subst s
  have hTop : j.appLE ⊤ ⊤ (by simp) = j.appTop := Scheme.Hom.appLE_eq_app j
  have hApp : (j ≫ U.ι).appLE U ⊤ h = U.topIso.inv ≫ j.appTop := by
    have hp := Scheme.Hom.appLE_comp_appLE j U.ι U ⊤ ⊤ (by simp) (by simp)
    rw [hι, hTop] at hp
    exact hp.symm
  rw [actualMarkedOpenEvaluation, hApp, Category.assoc]

section ScalarMaps

private theorem appLE_eq_of_morphism_eq {Z W : Scheme.{0}} {a b : Z ⟶ W}
    (hab : a = b) (U : W.Opens) (V : Z.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by
  subst b
  rfl

variable (g : Y ⟶ X) (s : Spec (CommRingCat.of R) ⟶ X) (t : Spec (CommRingCat.of K) ⟶ Y)

/-- The literal evaluation of the pulled-back point commutes with the actual original
restriction on the chosen open and the scalar map. -/
theorem actualMarkedOpenEvaluation_scalarChange
    (hPoint : t ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)
    (U : X.Opens) (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U)
    (ht : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ t ⁻¹ᵁ (g ⁻¹ᵁ U)) :
    (actualMarkedOpenEvaluation t (g ⁻¹ᵁ U) ht).comp (g.app U).hom =
      (algebraMap R K).comp (actualMarkedOpenEvaluation s U hs) := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hSquare : g.app U ≫ t.appLE (g ⁻¹ᵁ U) ⊤ ht = s.appLE U ⊤ hs ≫ u.appTop := by
    have hLeft := Scheme.Hom.appLE_comp_appLE t g U (g ⁻¹ᵁ U) ⊤ le_rfl ht
    rw [Scheme.Hom.appLE_eq_app] at hLeft
    have hTop : u.appLE ⊤ ⊤ (by simp) = u.appTop := Scheme.Hom.appLE_eq_app u
    have hRight := Scheme.Hom.appLE_comp_appLE u s U ⊤ ⊤ hs (by simp)
    rw [hTop] at hRight
    exact hLeft.trans ((appLE_eq_of_morphism_eq hPoint U ⊤ _ _).trans hRight.symm)
  apply RingHom.ext
  intro a
  change ((g.app U ≫ t.appLE (g ⁻¹ᵁ U) ⊤ ht) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) a =
    ((s.appLE U ⊤ hs ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
      CommRingCat.ofHom (algebraMap R K)) a
  rw [hSquare, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

/-- The original affine ring surjects onto its chosen pulled-back affine open when the
ground scalar map is surjective. -/
theorem actualAffineOpenScalarChange_app_surjective
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hScalars : Function.Surjective (algebraMap R K)) (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (g.app U) := by
  let A := Γ(X, U)
  let : Algebra R A := (affineGroundConstants q U).hom.toAlgebra
  let : Algebra K Γ(Y, g ⁻¹ᵁ U) := (affineGroundConstants p (g ⁻¹ᵁ U)).hom.toAlgebra
  let e := affineSectionTensorEquiv H U hU
  have hComp (a : A) : e ((1 : K) ⊗ₜ[R] a) = g.app U a := by
    rw [affineSectionTensorEquiv_tmul H U hU, map_one, one_mul]
  intro z
  obtain ⟨w, hw⟩ := e.surjective z
  obtain ⟨a, ha⟩ := Algebra.TensorProduct.includeRight_surjective A hScalars w
  exact ⟨a, (hComp a).symm.trans ((congrArg e ha).trans hw)⟩

end ScalarMaps

/-- For the actual Cartesian marking, the original parameter itself generates the
new affine evaluation kernel after any affine scalar change. -/
theorem actualMarkedOpenEvaluation_scalarKernel
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ q = 𝟙 _)
    (s' : Spec (CommRingCat.of K) ⟶ Y) (hs' : s' ≫ p = 𝟙 _)
    (hPoint : s' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)
    (U : X.Opens) (hU : IsAffineOpen U)
    (h : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U)
    (h' : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ s' ⁻¹ᵁ (g ⁻¹ᵁ U))
    (t : Γ(X, U)) (ht : RingHom.ker (actualMarkedOpenEvaluation s U h) = Ideal.span {t}) :
    RingHom.ker (actualMarkedOpenEvaluation s' (g ⁻¹ᵁ U) h') = Ideal.span {g.app U t} := by
  let A := Γ(X, U)
  let T := Γ(Y, g ⁻¹ᵁ U)
  let : Algebra R A := (affineGroundConstants q U).hom.toAlgebra
  let : Algebra K T := (affineGroundConstants p (g ⁻¹ᵁ U)).hom.toAlgebra
  let e := affineSectionTensorEquiv H U hU
  let ε : A →ₐ[R] R := actualMarkedOpenEvaluationAlgHom q s hs U h
  let δ : T →ₐ[K] K := actualMarkedOpenEvaluationAlgHom p s' hs' (g ⁻¹ᵁ U) h'
  let f := Algebra.TensorProduct.map (AlgHom.id R K) ε
  let c := Algebra.TensorProduct.rid R K K
  have hc : δ.toRingHom.comp (g.app U).hom = (algebraMap R K).comp ε.toRingHom :=
    actualMarkedOpenEvaluation_scalarChange g s s' hPoint U h h'
  have hEval : δ.toRingHom.comp e.toRingHom = c.toRingHom.comp f.toRingHom := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      change δ (e (a ⊗ₜ[R] b)) = c (f (a ⊗ₜ[R] b))
      rw [affineSectionTensorEquiv_tmul, map_mul,
        show affineGroundConstants p (g ⁻¹ᵁ U) a = algebraMap K T a from rfl, AlgHom.commutes,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul]
      change a * δ (g.app U b) = ε b • a
      rw [show δ (g.app U b) = algebraMap R K (ε b) from RingHom.congr_fun hc b,
        Algebra.smul_def, mul_comm]
  have hSurj : Function.Surjective ε := fun a => ⟨algebraMap R A a, ε.commutes a⟩
  have hk : (RingHom.ker δ.toRingHom).comap e.toRingHom = Ideal.span
      { (1 : K) ⊗ₜ[R] t } := by
    have hcKer : RingHom.ker (c.toRingHom.comp f.toRingHom) = RingHom.ker f.toRingHom :=
      RingHom.ker_comp_of_injective f.toRingHom (f := c.toRingHom) c.injective
    have hTensorKer : RingHom.ker f.toRingHom =
        (RingHom.ker ε.toRingHom).map
          (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) :=
      Algebra.TensorProduct.lTensor_ker (A := K) ε hSurj
    rw [RingHom.comap_ker, hEval, hcKer, hTensorKer]
    change (RingHom.ker (actualMarkedOpenEvaluation s U h)).map
      (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) = _
    rw [ht, Ideal.map_span, Set.image_singleton, Algebra.TensorProduct.includeRight_apply]
  change RingHom.ker δ.toRingHom = Ideal.span {g.app U t}
  rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker δ.toRingHom),
    hk, Ideal.map_span, Set.image_singleton]
  change Ideal.span {e ((1 : K) ⊗ₜ[R] t)} = _
  rw [affineSectionTensorEquiv_tmul, map_one, one_mul]

end General

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}

private abbrev k := IsLocalRing.ResidueField R

/-- The actual Cartier evaluation in the residue affine chart has the image of the same
original parameter as its kernel generator. -/
theorem actualMarkedOpenEvaluation_residueKernel
    {q : X ⟶ Spec (CommRingCat.of R)}
    {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))))
    (s : Spec (CommRingCat.of R) ⟶ X) (hS : s ≫ q = 𝟙 _)
    (s₀ : Spec (CommRingCat.of (k (R := R))) ⟶ Y) (hS₀ : s₀ ≫ p = 𝟙 _)
    (hPoint : s₀ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R)))) ≫ s)
    (U : X.Opens) (hU : IsAffineOpen U)
    (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U)
    (hs₀ : (⊤ : (Spec (CommRingCat.of (k (R := R)))).Opens) ≤ s₀ ⁻¹ᵁ (g ⁻¹ᵁ U))
    (t : Γ(X, U)) (hKer : RingHom.ker (actualMarkedOpenEvaluation s U hs) = Ideal.span {t}) :
    RingHom.ker (actualMarkedOpenEvaluation s₀ (g ⁻¹ᵁ U) hs₀) = Ideal.span {g.app U t} :=
  actualMarkedOpenEvaluation_scalarKernel H s hS s₀ hS₀ hPoint U hU hs hs₀ t hKer

end WP.AlgebraicGeometry.MarkedCurves
