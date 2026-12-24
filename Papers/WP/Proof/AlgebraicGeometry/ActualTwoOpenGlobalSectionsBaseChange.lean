import Papers.WP.Proof.AlgebraicGeometry.ActualTensorKernelProjectiveCokernel
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCech
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange

/-! Global sections on the original two affine opens commute with
arbitrary affine ground change where the actual first cokernel is projective. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev restrictSection {R : Type} [CommRing R] {S : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat R) S) {U V : Opens S} (h : V ≤ U) :=
  (F.obj.map (homOfLE h).op).hom

private abbrev toPair {R : Type} [CommRing R] {S : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat R) S) (U : Bool → Opens S) :=
  (restrictSection F (show U false ≤ ⊤ from le_top)).prod
    (restrictSection F (show U true ≤ ⊤ from le_top))

/-- The actual global sections are the compatible pairs on the specified opens. -/
def actualTwoOpenTopSectionsEquivKernel {R : Type} [CommRing R] {S : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat R) S) (U : Bool → Opens S) (hU : iSup U = ⊤) :
    F.obj.obj (op ⊤) ≃ₗ[R] (actualTwoOpenDifference F U).ker := by
  have h (a : F.obj.obj (op ⊤)) : toPair F U a ∈ (actualTwoOpenDifference F U).ker := by
    change restrictSection F inf_le_right (restrictSection F le_top a) -
      restrictSection F inf_le_left (restrictSection F le_top a) = 0
    apply sub_eq_zero.mpr
    have hc : F.obj.map (homOfLE (show U true ≤ ⊤ from le_top)).op ≫
        F.obj.map (homOfLE (show U false ⊓ U true ≤ U true from inf_le_right)).op =
          F.obj.map (homOfLE (show U false ≤ ⊤ from le_top)).op ≫
            F.obj.map (homOfLE (show U false ⊓ U true ≤ U false from inf_le_left)).op := by
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      exact congrArg F.obj.map (Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom hc a
  let e := (toPair F U).codRestrict _ h
  refine LinearEquiv.ofBijective e ⟨?_, ?_⟩
  · intro a b hab
    have hp : toPair F U a = toPair F U b := congrArg Subtype.val hab
    have hTop : (⊤ : Opens S) ≤ iSup U := hU.symm ▸ le_rfl
    apply F.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) hTop a b
    intro i
    cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  · intro a
    obtain ⟨b, h₀, h₁⟩ := exists_topSection_of_actualTwoOpenDifference_zero F U hU a.property
    exact ⟨b, Subtype.ext (Prod.ext h₀ h₁)⟩

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)
    [IsIso e] (U : Bool → X.Opens)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N
private abbrev V (i : Bool) := g ⁻¹ᵁ U i
private abbrev d := actualTwoOpenDifference (F (q := q) M) U
private abbrev d' := actualTwoOpenDifference (G (p := p) N) (V (g := g) U)
private abbrev C := (F (q := q) M).obj.obj (op (U false ⊓ U true))

set_option maxHeartbeats 900000 in
-- Compare the two literal affine coefficient maps before taking either actual kernel.
/-- The paired affine Čech kernel commutes with arbitrary scalar changes
when the original overlap is flat and the original cokernel is projective. -/
def actualGroundPullbackTwoOpenKernelEquiv
    (hA : ∀ i, IsAffineOpen (U i)) (hW : IsAffineOpen (U false ⊓ U true))
    [Module.Flat R (C (q := q) M U)]
    [Module.Projective R (C (q := q) M U ⧸ (d (q := q) M U).range)] :
    K ⊗[R] (d (q := q) M U).ker ≃ₗ[K] (d' (p := p) (g := g) N U).ker := by
  let E (i : Bool) := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p g H.w M N e (U i))
    (actualGroundPullbackSectionTensor_bijective_of_affine H M N e _ (hA i))
  let E₀ := (TensorProduct.prodRight R K K _ _).trans ((E false).prodCongr (E true))
  let E₁ := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p g H.w M N e (U false ⊓ U true))
    (actualGroundPullbackSectionTensor_bijective_of_affine H M N e _ hW)
  let a := AlgebraTensorModule.lTensor K K (d (q := q) M U)
  have hCom (z : K ⊗[R] ((F (q := q) M).obj.obj (op (U false)) ×
      (F (q := q) M).obj.obj (op (U true)))) : E₁ (a z) = d' (p := p) (g := g) N U (E₀ z) :=
    actualGroundPullbackTwoOpenTensor_difference q p g H.w M N e U z
  let k := E₀.toLinearMap.domRestrict a.ker
  have hk (z : a.ker) : k z ∈ (d' (p := p) (g := g) N U).ker := by
    change d' (p := p) (g := g) N U (E₀ z.val) = 0
    rw [← hCom, LinearMap.mem_ker.mp z.property, map_zero]
  let j := k.codRestrict _ hk
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      exact Subtype.ext (E₀.injective (congrArg Subtype.val h))
    · intro x
      let z := E₀.symm x.val
      have hz : z ∈ a.ker := by
        apply LinearMap.mem_ker.mpr
        apply E₁.injective
        rw [hCom, map_zero]
        change d' (p := p) (g := g) N U (E₀ (E₀.symm x.val)) = 0
        rw [E₀.apply_symm_apply]
        exact x.property
      exact ⟨⟨z, hz⟩, Subtype.ext (E₀.apply_symm_apply x.val)⟩
  exact (actualTensorKernelEquiv_of_projectiveCokernel (d (q := q) M U)).trans
    (LinearEquiv.ofBijective j hj)

/-- Global sections of the actual source module commute with arbitrary
base change once its literal two-open first cokernel is projective. -/
def actualGroundPullbackTwoOpenTopSectionsEquiv
    (hU : iSup U = ⊤) (hA : ∀ i, IsAffineOpen (U i)) (hW : IsAffineOpen (U false ⊓ U true))
    [Module.Flat R (C (q := q) M U)]
    [Module.Projective R (C (q := q) M U ⧸ (d (q := q) M U).range)] :
    K ⊗[R] (F (q := q) M).obj.obj (op ⊤) ≃ₗ[K] (G (p := p) N).obj.obj (op ⊤) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl K K)
      (actualTwoOpenTopSectionsEquivKernel (F (q := q) M) U hU)).trans
    ((actualGroundPullbackTwoOpenKernelEquiv H M N e U hA hW).trans
      (actualTwoOpenTopSectionsEquivKernel (G (p := p) N) (V (g := g) U)
        (g.iSup_preimage_eq_top hU)).symm)

end WP.AlgebraicGeometry.MarkedCurves
