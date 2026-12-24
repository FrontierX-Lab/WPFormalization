import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenGlobalSectionsBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFaithfullyFlatLift

/-! Universal scalar extension on the canonical section map. A two-open
calculation gives bijectivity, which descends through the actual square of
cartesian pullbacks over a faithfully flat cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section AffineCharts

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of B)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.algebraMap R B))
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e] (U : Bool → X.Opens)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N
private abbrev V (i : Bool) := g ⁻¹ᵁ U i
private abbrev difference := actualTwoOpenDifference (F (q := q) M) U
private abbrev C := (F (q := q) M).obj.obj (op (U false ⊓ U true))

variable (hU : iSup U = ⊤) (hA : ∀ i, IsAffineOpen (U i))
    (hW : IsAffineOpen (U false ⊓ U true))
    [Module.Flat R (C (q := q) M U)]
    [Module.Projective R (C (q := q) M U ⧸ (difference (q := q) M U).range)]

set_option maxHeartbeats 1350000 in
-- Compare the maps on the two affine components before gluing.
private theorem kernel_tmul (a : B) (s : (F (q := q) M).obj.obj (op ⊤)) :
    actualGroundPullbackTwoOpenKernelEquiv H M N e U hA hW
        (a ⊗ₜ[R] actualTwoOpenTopSectionsEquivKernel (F (q := q) M) U hU s) =
      actualTwoOpenTopSectionsEquivKernel (G (p := p) N) (V (g := g) U)
        (g.iSup_preimage_eq_top hU) (actualGroundPullbackSectionTensor q p g H.w M N e ⊤
          (a ⊗ₜ[R] s)) := by
  let r (i : Bool) := ((F (q := q) M).obj.map
    (homOfLE (show U i ≤ ⊤ from le_top)).op).hom
  apply Subtype.ext
  change actualGroundPullbackTwoOpenTensor q p g H.w M N e U
    (a ⊗ₜ[R] (r false s, r true s)) = _
  rw [actualGroundPullbackTwoOpenTensor_tmul]
  exact Prod.ext
    (actualGroundPullbackSectionTensor_restrict q p g H.w M N e
      (show U false ≤ ⊤ from le_top) (a ⊗ₜ[R] s))
    (actualGroundPullbackSectionTensor_restrict q p g H.w M N e
      (show U true ≤ ⊤ from le_top) (a ⊗ₜ[R] s))

include hU hA hW in
/-- The canonical tensor map on global sections is bijective over every
affine base change if the two-open difference has projective cokernel. -/
theorem actualGroundPullbackTopSectionsTensor_bijective_of_projectiveCokernel :
    Function.Bijective (actualGroundPullbackSectionTensor q p g H.w M N e ⊤) := by
  let J := actualTwoOpenTopSectionsEquivKernel (F (q := q) M) U hU
  let L := actualTwoOpenTopSectionsEquivKernel (G (p := p) N) (V (g := g) U)
    (g.iSup_preimage_eq_top hU)
  let E := actualGroundPullbackTwoOpenKernelEquiv H M N e U hA hW
  let I := AlgebraTensorModule.congr (LinearEquiv.refl B B) J
  let τ := actualGroundPullbackSectionTensor q p g H.w M N e ⊤
  have he : τ = (I.trans (E.trans L.symm)).toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      apply L.injective
      change L (τ (a ⊗ₜ[R] s)) = L (L.symm (E (I (a ⊗ₜ[R] s))))
      rw [L.apply_symm_apply]
      exact (kernel_tmul H M N e U hU hA hW a s).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  change Function.Bijective τ
  rw [he]
  exact (I.trans (E.trans L.symm)).bijective

end AffineCharts

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
  [Module.FaithfullyFlat R T]

private abbrev D (R A T : Type) [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] := A ⊗[R] T

section Tensor

variable {P Q P' Q' : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup P']
  [AddCommGroup Q'] [Module R P] [Module A Q] [Module T P'] [Module (D R A T) Q']

set_option maxHeartbeats 900000 in
-- The two routes out of the original module tensor over different intermediate rings.
private theorem tensorSquare
    (t : A ⊗[R] P →ₗ[A] Q) (t' : D R A T ⊗[T] P' →ₗ[D R A T] Q')
    (V : T ⊗[R] P ≃ₗ[T] P') (W : D R A T ⊗[A] Q ≃ₗ[D R A T] Q')
    (h : ∀ s, t' (1 ⊗ₜ[T] V (1 ⊗ₜ[R] s)) = W (1 ⊗ₜ[A] t (1 ⊗ₜ[R] s)))
    (ht : Function.Bijective t') : Function.Bijective t := by
  let B := D R A T
  let E := (AlgebraTensorModule.cancelBaseChange R A B B P).trans
    ((AlgebraTensorModule.cancelBaseChange R T B B P).symm.trans
      (AlgebraTensorModule.congr (LinearEquiv.refl B B) V))
  let j := AlgebraTensorModule.lTensor B B t
  have h₀ (b : B) (s : P) :
      t' (b ⊗ₜ[T] V (1 ⊗ₜ[R] s)) = W (b ⊗ₜ[A] t (1 ⊗ₜ[R] s)) := by
    have hb := congrArg (b • ·) (h s)
    rwa [← map_smul, ← map_smul, smul_tmul', smul_tmul', smul_eq_mul, mul_one] at hb
  have hE : t'.comp E.toLinearMap = W.toLinearMap.comp j := by
    let : Module A Q' := Module.compHom Q' (algebraMap A B)
    let : IsScalarTower A B Q' := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    apply AlgebraTensorModule.ext
    intro b x
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      change t' ((a • b) ⊗ₜ[T] V (1 ⊗ₜ[R] s)) = W (b ⊗ₜ[A] t (a ⊗ₜ[R] s))
      rw [h₀, smul_tmul]
      have he : a ⊗ₜ[R] s = a • ((1 : A) ⊗ₜ[R] s) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul]
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective A B t).mp
  have hcomp : Function.Bijective (W.toLinearMap.comp j) := by
    rw [← hE]
    exact ht.comp E.bijective
  exact ⟨fun _ _ hxy => hcomp.injective (congrArg W hxy), fun y => by
    obtain ⟨x, hx⟩ := hcomp.surjective (W y)
    exact ⟨x, W.injective hx⟩⟩

end Tensor

variable {X Y X' Y' : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of A)}
  {q' : X' ⟶ Spec (CommRingCat.of T)} {p' : Y' ⟶ Spec (CommRingCat.of (D R A T))}
  {u : Y ⟶ X} {v : X' ⟶ X} {w : Y' ⟶ Y} {u' : Y' ⟶ X'}
  (hu : u ≫ q = p ≫ Spec.algebraMap R A)
  (hu' : u' ≫ q' = p' ≫ Spec.algebraMap T (D R A T))
  (Hv : IsPullback v q' q (Spec.algebraMap R T))
  (Hw : IsPullback w p' p (Spec.algebraMap A (D R A T)))
  (h : u' ≫ v = w ≫ u)
  (M : X.Modules) (N : Y.Modules) (α : (Scheme.Modules.pullback u).obj M ≅ N)

private abbrev comparison :
    (Scheme.Modules.pullback u').obj ((Scheme.Modules.pullback v).obj M) ≅
      (Scheme.Modules.pullback w).obj N :=
  (Scheme.Modules.pullbackComp u' v).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    ((Scheme.Modules.pullbackComp w u).app M).symm ≪≫ (Scheme.Modules.pullback w).mapIso α

include Hv Hw

set_option maxHeartbeats 1500000 in
-- Retain the four actual morphisms and the comparison between iterated pullbacks.
/-- The canonical map after arbitrary affine change is bijective if it is
bijective after extending the source and target to the same flat cover. -/
theorem actualGroundPullbackTopSectionsTensor_bijective_of_faithfullyFlat_square
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    [QuasiCompact q] [IsSeparated q] [QuasiCompact p] [IsSeparated p]
    (hs : Function.Bijective (actualGroundPullbackSectionTensor q' p' u' hu'
      ((Scheme.Modules.pullback v).obj M) ((Scheme.Modules.pullback w).obj N)
      (comparison h M N α).hom ⊤)) :
    Function.Bijective (actualGroundPullbackSectionTensor q p u hu M N α.hom ⊤) := by
  let M' := (Scheme.Modules.pullback v).obj M
  let N' := (Scheme.Modules.pullback w).obj N
  let β := comparison h M N α
  let V := actualGroundPullbackTopSectionsTensorEquiv_of_flat Hv M M' (𝟙 _)
  let W := actualGroundPullbackTopSectionsTensorEquiv_of_flat Hw N N' (𝟙 _)
  refine tensorSquare _ _ V W ?_ hs
  intro s
  change actualGroundPullbackSectionTensor q' p' u' hu' M' N' β.hom ⊤
      (1 ⊗ₜ[T] actualGroundPullbackSectionTensor q q' v Hv.w M M' (𝟙 _) ⊤ (1 ⊗ₜ[R] s)) =
    actualGroundPullbackSectionTensor p p' w Hw.w N N' (𝟙 _) ⊤
      (1 ⊗ₜ[A] actualGroundPullbackSectionTensor q p u hu M N α.hom ⊤ (1 ⊗ₜ[R] s))
  simp only [actualGroundPullbackSectionTensor_tmul, one_smul]
  refine actualGroundPullbackTopSections_square hu hu' Hv.w Hw.w h
    M N M' N' α.hom β.hom (𝟙 _) (𝟙 _) ?_ s
  change (Scheme.Modules.pullbackComp u' v).inv.app M ≫
      (Scheme.Modules.pullback u').map (𝟙 M') ≫ β.hom =
    (Scheme.Modules.pullbackCongr h).hom.app M ≫ (Scheme.Modules.pullbackComp w u).inv.app M ≫
      (Scheme.Modules.pullback w).map α.hom ≫ 𝟙 N'
  have hi : (Scheme.Modules.pullback u').map (𝟙 M') ≫ β.hom = β.hom :=
    (congrArg (· ≫ β.hom) ((Scheme.Modules.pullback u').map_id M')).trans (Category.id_comp _)
  rw [hi, Category.comp_id ((Scheme.Modules.pullback w).map α.hom)]
  exact ((Scheme.Modules.pullbackComp u' v).app M).inv_hom_id_assoc _

end WP.AlgebraicGeometry.MarkedCurves
