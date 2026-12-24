import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackTensor
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Functorial scalar extension of the genuine ordered Čech cochains of
the original scheme-module sheaves. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N

variable {m : ℕ} (U : Fin m → X.Opens)
private abbrev V (i : Fin m) := g ⁻¹ᵁ U i
private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev W {n : ℕ} (s : T (m := m) n) := ⨅ i, U (s.val i)

private theorem preimage_intersection {n : ℕ} (s : T (m := m) n) :
    g ⁻¹ᵁ W U s = W (V g U) s := by
  apply Opens.ext
  change (((Opens.map g.base).obj (W U s) : Y.Opens) : Set Y) = (W (V g U) s : Set Y)
  rw [Opens.map_coe, Opens.coe_iInf, Opens.coe_iInf, Set.preimage_iInter]
  rfl

private def orderedIntersectionTensor {n : ℕ} (s : T (m := m) n) :
    (K ⊗[R] (F q M).obj.obj (op (W U s))) →ₗ[K] (G p N).obj.obj (op (W (V g U) s)) :=
  (((G p N).obj.map (eqToHom (preimage_intersection g U s).symm).op).hom).comp
    (actualGroundPullbackSectionTensor q p g h M N e (W U s))

/-- The canonical scalar extension map to the actual ordered Čech term
after base change, in every degree. -/
def actualGroundPullbackOrderedCechTensor (n : ℕ) :
    (K ⊗[R] (actualFiniteOrderedCechComplex (F q M) U).X n) →ₗ[K]
      (actualFiniteOrderedCechComplex (G p N) (V g U)).X n := by
  classical
  let J := T (m := m) n
  let : Fintype J := Fintype.ofFinite J
  let A (s : J) : Type := (F q M).obj.obj (op (W U s))
  exact (LinearMap.pi (fun s : J => (orderedIntersectionTensor q p g h M N e U s).comp
    (LinearMap.proj s))).comp (TensorProduct.piRight R K K A).toLinearMap

@[simp] theorem actualGroundPullbackOrderedCechTensor_tmul (n : ℕ) (a : K)
    (z : (actualFiniteOrderedCechComplex (F q M) U).X n) (s : T (m := m) n) :
    actualGroundPullbackOrderedCechTensor q p g h M N e U n (a ⊗ₜ[R] z) s =
      orderedIntersectionTensor q p g h M N e U s (a ⊗ₜ[R] z s) := rfl

/-- If each actual local section comparison is bijective, the exact map of
ordered cochains is precisely the product scalar extension isomorphism. -/
theorem actualGroundPullbackOrderedCechTensor_bijective (n : ℕ)
    (hBij : ∀ s : T (m := m) n, Function.Bijective
      (actualGroundPullbackSectionTensor q p g h M N e (W U s))) :
    Function.Bijective (actualGroundPullbackOrderedCechTensor q p g h M N e U n) := by
  classical
  let J := T (m := m) n
  let : Fintype J := Fintype.ofFinite J
  let A (s : J) : Type := (F q M).obj.obj (op (W U s))
  let j (s : J) := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p g h M N e (W U s)) (hBij s)
  let k (s : J) :=
    ((G p N).obj.mapIso (eqToIso (preimage_intersection g U s).symm).op).toLinearEquiv
  exact ((TensorProduct.piRight R K K A).trans (LinearEquiv.piCongrRight
    (fun s : J => (j s).trans (k s)))).bijective

private theorem orderedIntersectionTensor_restrict {n k : ℕ}
    (s : T (m := m) n) (t : T (m := m) k)
    (i : W U s ≤ W U t) (i' : W (V g U) s ≤ W (V g U) t)
    (a : K ⊗[R] (F q M).obj.obj (op (W U t))) :
    orderedIntersectionTensor q p g h M N e U s
      (AlgebraTensorModule.lTensor K K ((F q M).obj.map (homOfLE i).op).hom a) =
    (G p N).obj.map (homOfLE i').op (orderedIntersectionTensor q p g h M N e U t a) := by
  let b := actualGroundPullbackSectionTensor q p g h M N e (W U t) a
  let P := (G p N).obj
  let j := (Opens.map g.base).map (homOfLE i)
  let r := (eqToHom (preimage_intersection g U s).symm : W (V g U) s ⟶ g ⁻¹ᵁ W U s)
  let w := (eqToHom (preimage_intersection g U t).symm : W (V g U) t ⟶ g ⁻¹ᵁ W U t)
  have hcomp : P.map j.op ≫ P.map r.op = P.map w.op ≫ P.map (homOfLE i').op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg P.map (Subsingleton.elim _ _)
  exact (congrArg (P.map r.op)
      (actualGroundPullbackSectionTensor_restrict q p g h M N e i a)).trans
    (ConcreteCategory.congr_hom hcomp b)

/-- The canonical section comparisons commute with the actual alternating
differential, over arbitrary affine scalar extension and in all degrees. -/
theorem actualGroundPullbackOrderedCechTensor_differential (n : ℕ)
    (z : K ⊗[R] (actualFiniteOrderedCechComplex (F q M) U).X n) :
    actualGroundPullbackOrderedCechTensor q p g h M N e U (n + 1)
      (AlgebraTensorModule.lTensor K K
        ((actualFiniteOrderedCechComplex (F q M) U).d n (n + 1)).hom z)
      = (actualFiniteOrderedCechComplex (G p N) (V g U)).d n (n + 1)
        (actualGroundPullbackOrderedCechTensor q p g h M N e U n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a z =>
      funext s
      rw [AlgebraTensorModule.lTensor_tmul, actualGroundPullbackOrderedCechTensor_tmul,
        actualFiniteOrderedCechComplex_d_apply, actualFiniteOrderedCechComplex_d_apply]
      simp only [actualGroundPullbackOrderedCechTensor_tmul, tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      let t := (⟨s.val ∘ i.succAbove,s.property.comp (Fin.strictMono_succAbove i)⟩ : T (m := m) n)
      let e₀ : W U s ≤ W U t := le_iInf fun j => iInf_le (fun l => U (s.val l)) (i.succAbove j)
      let e₁ : W (V g U) s ≤ W (V g U) t :=
        le_iInf fun j => iInf_le (fun l => V g U (s.val l)) (i.succAbove j)
      let r := ((F q M).obj.map (homOfLE e₀).op).hom
      have hsign : a ⊗ₜ[R] (((-1 : ℤ) ^ i.val) • r (z t)) =
          ((-1 : ℤ) ^ i.val) • (a ⊗ₜ[R] r (z t)) :=
        map_zsmul (TensorProduct.mk R K _ a) ((-1 : ℤ) ^ i.val) (r (z t))
      rw [hsign, map_zsmul]
      have hc := orderedIntersectionTensor_restrict q p g h M N e U s t e₀ e₁
        (a ⊗ₜ[R] z t)
      rw [AlgebraTensorModule.lTensor_tmul] at hc
      exact congrArg (((-1 : ℤ) ^ i.val) • ·) hc
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The exact map in degree zero agrees on global sections with the
original pullback adjunction. -/
theorem actualGroundPullbackOrderedCechTensor_topCochain
    (a : (F q M).obj.obj (op ⊤)) :
    actualGroundPullbackOrderedCechTensor q p g h M N e U 0
        ((1 : K) ⊗ₜ[R] (actualFiniteOrderedCech_topCochain (F q M) U a)) =
      actualFiniteOrderedCech_topCochain (G p N) (V g U)
        (actualGroundPullbackSection q p g h M N e ⊤ a) := by
  funext s
  rw [actualGroundPullbackOrderedCechTensor_tmul]
  let P := (G p N).obj
  let W₀ := W U s
  let W₁ := W (V g U) s
  let i : W₀ ≤ ⊤ := le_top
  let j := (Opens.map g.base).map (homOfLE i)
  let r : W₁ ⟶ g ⁻¹ᵁ W₀ := eqToHom (preimage_intersection g U s).symm
  let b := actualGroundPullbackSection q p g h M N e ⊤ a
  have hcomp : P.map j.op ≫ P.map r.op = P.map (homOfLE (show W₁ ≤ ⊤ from le_top)).op := by
    rw [← Functor.map_comp]
    exact congrArg P.map (Subsingleton.elim _ _)
  change P.map r.op (actualGroundPullbackSectionTensor q p g h M N e W₀
    ((1 : K) ⊗ₜ[R] (M.presheaf.map (homOfLE i).op a))) = _
  rw [actualGroundPullbackSectionTensor_tmul,one_smul]
  exact (congrArg (P.map r.op)
    (actualGroundPullbackSection_restrict q p g h M N e i a)).trans
      (ConcreteCategory.congr_hom hcomp b)

end WP.AlgebraicGeometry.MarkedCurves
