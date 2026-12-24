import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCech
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! First cohomology over an original two-open affine cover commutes with
arbitrary scalar change via the literal difference cokernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)
    [IsIso e] (U : Bool → X.Opens)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N
private abbrev V (i : Bool) := g ⁻¹ᵁ U i
private abbrev E₁ := (F (q := q) M).obj.obj (op (U false ⊓ U true))
private abbrev E₂ := (G (p := p) N).obj.obj (op (V (g := g) U false ⊓ V (g := g) U true))
private abbrev d₁ := actualTwoOpenDifference (F (q := q) M) U
private abbrev d₂ := actualTwoOpenDifference (G (p := p) N) (V (g := g) U)

set_option maxHeartbeats 950000 in
-- Right exactness is applied to the actual affine coefficient difference.
/-- The cokernel of the actual difference on two affine opens commutes with
arbitrary base change on the original affine ground. -/
def actualGroundPullbackTwoOpenCokernelEquiv
    (hA : ∀ i : Bool, IsAffineOpen (U i)) (hW : IsAffineOpen (U false ⊓ U true)) :
    K ⊗[R] (E₁ (q := q) M U ⧸ (d₁ (q := q) M U).range) ≃ₗ[K]
      E₂ (p := p) (g := g) N U ⧸ (d₂ (p := p) (g := g) N U).range := by
  let P := (d₁ (q := q) M U).range
  let T : Submodule K (K ⊗[R] E₁ (q := q) M U) :=
    (AlgebraTensorModule.lTensor (R := R) K K P.subtype).range
  let Q := (d₂ (p := p) (g := g) N U).range
  let τ := actualGroundPullbackSectionTensor q p g H.w M N e (U false ⊓ U true)
  let E := LinearEquiv.ofBijective τ
    (actualGroundPullbackSectionTensor_bijective_of_affine H M N e _ hW)
  let τ₀ := actualGroundPullbackTwoOpenTensor q p g H.w M N e U
  have h₀ : Function.Surjective τ₀ := by
    have h₀ (i : Bool) := actualGroundPullbackSectionTensor_bijective_of_affine H M N e _ (hA i)
    intro z
    obtain ⟨x, hx⟩ := (h₀ false).surjective z.1
    obtain ⟨y, hy⟩ := (h₀ true).surjective z.2
    refine ⟨(TensorProduct.prodRight R K K _ _).symm (x, y), ?_⟩
    change ((actualGroundPullbackSectionTensor q p g H.w M N e (U false)).prodMap
      (actualGroundPullbackSectionTensor q p g H.w M N e (U true)))
      ((TensorProduct.prodRight R K K _ _) ((TensorProduct.prodRight R K K _ _).symm (x, y))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext hx hy
  have hT : ∀ z, z ∈ T ↔ z ∈ ((d₁ (q := q) M U).lTensor K).range := by
    intro z
    change z ∈ (P.subtype.lTensor K).range ↔ _
    rw [LinearMap.lTensor_range (g := d₁ (q := q) M U) K]
  have h : T.map E.toLinearMap = Q := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := (hT w).mp hw
      exact ⟨τ₀ x, (actualGroundPullbackTwoOpenTensor_difference q p g H.w M N e U x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := h₀ x
      exact ⟨(d₁ (q := q) M U).lTensor K y, (hT _).mpr ⟨y, rfl⟩,
        actualGroundPullbackTwoOpenTensor_difference q p g H.w M N e U y⟩
  exact (AlgebraTensorModule.tensorQuotientEquiv (R := R) K R K P).trans
    (Submodule.Quotient.equiv T Q E h)

private abbrev labels (i : Fin 2) : Bool := decide (i = 1)

private theorem finTwoCover {Z : Scheme.{0}} (U : Bool → Z.Opens) (hU : iSup U = ⊤) :
    (⨆ i : Fin 2, U (labels i)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x)
  cases i
  · exact Opens.mem_iSup.mpr ⟨0, hi⟩
  · exact Opens.mem_iSup.mpr ⟨1, hi⟩

/-- Native first cohomology on an actual two-open affine cover commutes
with arbitrary affine ground change, including reduction to a residue field. -/
def actualGroundPullbackTwoOpenNativeH1Equiv [N.IsQuasicoherent]
    (hU : iSup U = ⊤) (hA : ∀ i : Bool, IsAffineOpen (U i))
    (hW : IsAffineOpen (U false ⊓ U true)) :
    K ⊗[R] actualNativeAffineModuleCohomology q M 1 ≃ₗ[K]
      actualNativeAffineModuleCohomology p N 1 := by
  let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let E := (actualTwoOpenCechQuotientEquivH1 (F (q := q) M) U).trans
    (actualAffineModuleCechH1LinearEquivNative q M (fun i => U (labels i))
      (fun i => hA (labels i)) (finTwoCover U hU))
  let E' := (actualTwoOpenCechQuotientEquivH1 (G (p := p) N) (V (g := g) U)).trans
    (actualAffineModuleCechH1LinearEquivNative p N (fun i => V (g := g) U (labels i))
      (fun i => (hA (labels i)).preimage g) (finTwoCover _ (g.iSup_preimage_eq_top hU)))
  exact (AlgebraTensorModule.congr (LinearEquiv.refl K K) E.symm).trans
    ((actualGroundPullbackTwoOpenCokernelEquiv H M N e U hA hW).trans E')

end WP.AlgebraicGeometry.MarkedCurves
