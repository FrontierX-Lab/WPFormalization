import Papers.WP.Proof.AlgebraicGeometry.ActualValuationAtlasAlignment

/-! Transport of canonical differential coefficients through an affine
chart map, including the scalar extension of a nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E T : Type} [CommRing E] [CommRing T]

/-- Equality of two derivations with the same scalar map can be checked
before a formally unramified restriction, even for different base rings. -/
theorem actualValuationDerivative_unique (A : Type) [CommRing A] [Algebra A E]
    [Algebra.FormallyUnramified A E] (φ : E →+* T) (d e : E → T)
    (hd : ∀ a b, d (a + b) = d a + d b) (he : ∀ a b, e (a + b) = e a + e b)
    (ld : ∀ a b, d (a * b) = φ a * d b + φ b * d a)
    (le : ∀ a b, e (a * b) = φ a * e b + φ b * e a)
    (h : ∀ a, d (algebraMap A E a) = e (algebraMap A E a)) (a : E) : d a = e a := by
  let _ : Algebra E T := φ.toAlgebra
  let _ : Algebra A T := (φ.comp (algebraMap A E)).toAlgebra
  let _ : IsScalarTower A E T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let δ (a : E) := d a - e a
  have lp (a b : E) : δ (a * b) = φ a * δ b + φ b * δ a := by
    dsimp only [δ]
    rw [ld,le,mul_sub,mul_sub,add_sub_add_comm]
  have hz (a : A) : δ (algebraMap A E a) = 0 := sub_eq_zero.mpr (h a)
  let D' : Derivation A E T :=
    { toFun := δ
      map_add' := fun a b => by dsimp only [δ]; rw [hd,he,add_sub_add_comm]
      map_smul' := fun x a => by
        change δ (x • a) = x • δ a
        rw [Algebra.smul_def,lp,hz,mul_zero,add_zero]
        exact (Algebra.smul_def x (δ a)).symm
      map_one_eq_zero' := by change δ 1 = 0; simpa using hz 1
      leibniz' := lp }
  let _ := (KaehlerDifferential.linearMapEquivDerivation A E (M := T)).surjective.subsingleton
  have ha := DFunLike.congr_fun (Subsingleton.elim D' 0) a
  exact sub_eq_zero.mp ha

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of S)}
  {x : X} {y : Y} (F : ActualRelativeCanonicalModuleFrame p x)
  (G : ActualRelativeCanonicalModuleFrame q y) (f : Y ⟶ X)

open ActualRelativeCanonicalModuleFrame

private abbrev δ (F : ActualRelativeCanonicalModuleFrame p x) (a : F.ring) : F.ring :=
  letI := F.ground
  F.frame.symm (F.line.fundamental (D R F.ring a))

set_option maxHeartbeats 1500000 in
-- An affine subopen of an actual frame is étale over its coordinate ring.
/-- Compute the differential of an arbitrary restricted coordinate using
the affine chart comparison only on original coordinates. -/
theorem actualValuationDerivative_transport (μ : F.ring ⟶ G.ring)
    (hμ : Spec.map μ ≫ F.toOriginal = G.toOriginal ≫ f)
    (hd : ∀ a, δ G (μ a) = μ (δ F a)) {W : X.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen (f ⁻¹ᵁ W))
    (i : W ≤ F.originalOpen) (j : f ⁻¹ᵁ W ≤ G.originalOpen) (a : Γ(X,W)) :
    G.overlapDifferentialCoefficient hV j (f.app W a) =
      f.app W (F.overlapDifferentialCoefficient hW i a) := by
  let := F.ground
  let := G.ground
  let := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let := actualAffineMapAlgebra (hV.fromSpec ≫ q)
  let := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let := actualAffineMapAlgebra (G.fromAffineOpen hV j)
  let := F.overlapGroundTower hW i
  let := G.overlapGroundTower hV j
  let := F.overlapEtale hW i
  let := G.overlapEtale hV j
  let E := Γ(X,W)
  let T := Γ(Y,f ⁻¹ᵁ W)
  let d := ((extensionFrame (T := E) F.frame).symm.toLinearMap.comp
    (F.line.extensionFundamental (T := E))).compDer (D R E)
  let e := ((extensionFrame (T := T) G.frame).symm.toLinearMap.comp
    (G.line.extensionFundamental (T := T))).compDer (D S T)
  let φ := (f.app W).hom
  have H (b : F.ring) : φ (algebraMap F.ring E b) = algebraMap G.ring T (μ b) := by
    have hs : Spec.map (f.app W) ≫ F.fromAffineOpen hW i =
        G.fromAffineOpen hV j ≫ Spec.map μ := by
      apply (cancel_mono F.toOriginal).mp
      rw [Category.assoc,F.fromAffineOpen_comp,Category.assoc,hμ,← Category.assoc,
        G.fromAffineOpen_comp]
      have h := hW.SpecMap_appLE_fromSpec f hV le_rfl
      rw [f.appLE_eq_app] at h
      exact h
    have hr : Spec.preimage (F.fromAffineOpen hW i) ≫ f.app W =
        μ ≫ Spec.preimage (G.fromAffineOpen hV j) := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_preimage,Spec.map_comp,Spec.map_preimage,hs]
    exact ConcreteCategory.congr_hom hr b
  refine actualValuationDerivative_unique F.ring φ (fun b => e (φ b))
    (fun b => φ (d b)) ?_ ?_ ?_ ?_ ?_ a
  · intro b c
    rw [map_add,map_add]
  · intro b c
    rw [map_add,map_add]
  · intro b c
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  · intro b c
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  · intro b
    rw [H]
    have hb : d (algebraMap F.ring E b) = algebraMap F.ring E (δ F b) :=
      F.overlapDifferentialCoefficient_algebraMap hW i b
    have hc : e (algebraMap G.ring T (μ b)) = algebraMap G.ring T (δ G (μ b)) :=
      G.overlapDifferentialCoefficient_algebraMap hV j (μ b)
    rw [hb,hc,hd,H]

end WP.AlgebraicGeometry.MarkedCurves
