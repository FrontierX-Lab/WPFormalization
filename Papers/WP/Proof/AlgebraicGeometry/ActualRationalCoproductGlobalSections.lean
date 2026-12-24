import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.AlgebraicGeometry.Limits

/-! Evaluate the genuine global sections on an actual coproduct of ground points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {W : Scheme.{0}} {ι : Type}
  (q : W ⟶ Spec (CommRingCat.of K)) (e : (∐ fun _ : ι => Spec (CommRingCat.of K)) ≅ W)

private abbrev D (_ : ι) := Spec (CommRingCat.of K)
private abbrev a (i : ι) : Spec (CommRingCat.of K) ⟶ W := Sigma.ι (D (K := K)) i ≫ e.hom

private def evaluations : Γ(W, ⊤) →+* (ι → K) :=
  RingHom.pi fun i => (GroundSections.evaluation (a e i)).hom

private theorem evaluations_bijective : Function.Bijective (evaluations e) := by
  constructor
  · intro s t h
    have hLeft (u : Γ(W, ⊤)) : e.inv.appTop (e.hom.appTop u) = u := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rfl
    apply (show Function.LeftInverse e.inv.appTop e.hom.appTop from hLeft).injective
    apply (sigmaOpenCover (D (K := K))).ext_elem
    intro i
    have hi : (a e i).appTop s = (a e i).appTop t :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective (congr_fun h i)
    change (Sigma.ι (D (K := K)) i).appTop (e.hom.appTop s) =
      (Sigma.ι (D (K := K)) i).appTop (e.hom.appTop t)
    unfold a at hi
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply] at hi
    exact hi
  · intro b
    let π (i : ι) := CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => K) i)
    let φ : W ⟶ Spec (CommRingCat.of (ι → K)) := e.inv ≫ Sigma.desc (fun i => Spec.map (π i))
    refine ⟨GroundSections.constants φ b, ?_⟩
    funext i
    have hi : a e i ≫ φ = Spec.map (π i) := by
      simp only [a, φ, Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_comp_desc]
    change ((GroundSections.constants φ ≫ (a e i).appTop) ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom) b = b i
    rw [GroundSections.constants_naturality, hi, GroundSections.constants,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

private def evaluationRingEquiv : Γ(W, ⊤) ≃+* (ι → K) :=
  RingEquiv.ofBijective (evaluations e) (evaluations_bijective e)

private theorem evaluationRingEquiv_apply (s : Γ(W, ⊤)) (i : ι) :
    evaluationRingEquiv e s i = GroundSections.evaluation (a e i) s := rfl

/-- Evaluating on the actual attaching points identifies the genuine
global sections of their coproduct with functions to the ground field. -/
def actualRationalCoproductGlobalSectionsEquiv (hGround : ∀ i, a e i ≫ q = 𝟙 _) :
    (affineGroundStructureModuleSheaf q).obj.obj (op ⊤) ≃ₗ[K] (ι → K) := by
  refine { __ := (evaluationRingEquiv e).toAddEquiv, map_smul' := ?_ }
  intro b s
  funext i
  let s₀ : Γ(W, ⊤) := s
  let f := (initialOpOfTerminal isTerminalTop).to (op (⊤ : W.Opens))
  change evaluationRingEquiv e (W.presheaf.map f ((GroundSections.constants q) b) * s₀) i =
    b * evaluationRingEquiv e s₀ i
  have hf : f = 𝟙 (op (⊤ : W.Opens)) := Subsingleton.elim _ _
  rw [hf, W.presheaf.map_id]
  change evaluationRingEquiv e ((GroundSections.constants q) b * s₀) i =
    b * evaluationRingEquiv e s₀ i
  rw [evaluationRingEquiv_apply, evaluationRingEquiv_apply, map_mul]
  exact congrArg (· * GroundSections.evaluation (a e i) s₀)
    (ConcreteCategory.congr_hom (GroundSections.constants_evaluation q (a e i) (hGround i)) b)

end WP.AlgebraicGeometry.MarkedCurves
