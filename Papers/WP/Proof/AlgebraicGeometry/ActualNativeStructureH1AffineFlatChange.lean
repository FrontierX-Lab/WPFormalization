import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.LinearCocycleScalarExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualNativeAffineH1LinearComparison
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Extension of the actual affine ground ring in native structure sheaf H¹ of a
compact separated scheme, computed on a finite affine cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

abbrev affinePulledCover : Fin n → Y.Opens := fun i => g ⁻¹ᵁ U i

/-- The scalar extension of the actual degree-zero cochains. -/
abbrev affinePullbackCechDegreeZero := affinePullbackFiniteSectionProduct H U hU

/-- The scalar extension of the actual degree-one cochains. -/
def affinePullbackCechDegreeOne :
    (L ⊗[K] (∀ j k, (affineGroundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k)))) ≃ₗ[L]
      (∀ j k, (affineGroundStructureModuleSheaf p).obj.obj (op (affinePulledCover (g := g) U j ⊓
        affinePulledCover (g := g) U k))) :=
  (TensorProduct.piRight K L L
    (fun j => ∀ k, (affineGroundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k)))).trans
      (LinearEquiv.piCongrRight fun j =>
        affinePullbackFiniteSectionProduct H (fun k => U j ⊓ U k) (fun k => (hU j).inf (hU k)))

/-- The scalar extension of the actual degree-two cochains. -/
def affinePullbackCechDegreeTwo :
    (L ⊗[K] (∀ j k l, (affineGroundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))) ≃ₗ[L]
      (∀ j k l, (affineGroundStructureModuleSheaf p).obj.obj
        (op (CechTripleOpen (affinePulledCover (g := g) U) j k l))) :=
  (TensorProduct.piRight K L L
    (fun j => ∀ k l, (affineGroundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))).trans
      (LinearEquiv.piCongrRight fun j =>
        (TensorProduct.piRight K L L
          (fun k => ∀ l,
            (affineGroundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))).trans
            (LinearEquiv.piCongrRight fun k =>
              affinePullbackFiniteSectionProduct H (CechTripleOpen U j k)
                (fun l => ((hU j).inf (hU k)).inf (hU l))))

@[simp]
theorem affinePullbackCechDegreeOne_tmul (a : L)
    (s : ∀ j k, (affineGroundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k))) (j k : Fin n) :
    affinePullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) j k =
      affinePullbackStructureSectionTensor H (U j ⊓ U k) ((hU j).inf (hU k))
        (a ⊗ₜ[K] s j k) := rfl

@[simp]
theorem affinePullbackCechDegreeTwo_tmul (a : L)
    (s : ∀ j k l, (affineGroundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))
    (j k l : Fin n) :
    affinePullbackCechDegreeTwo H U hU (a ⊗ₜ[K] s) j k l =
      affinePullbackStructureSectionTensor H (CechTripleOpen U j k l)
        (((hU j).inf (hU k)).inf (hU l)) (a ⊗ₜ[K] s j k l) := rfl

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))

/-- The original degree-zero differential with codomain in all one-cochains. -/
abbrev affineOpenCoverZeroCochainDifferential {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  (openCoverOneCocycleSubmodule F V).subtype.comp (openCoverZeroLinearDifferential F V)

private abbrev restriction {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) {V W : Z.Opens} (h : W ≤ V) :
    F.obj.obj (op V) →ₗ[E] F.obj.obj (op W) := (F.obj.map (homOfLE h).op).hom

private theorem pulledRestriction_tmul {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)
    (a : L) (x : (affineGroundStructureModuleSheaf q).obj.obj (op V)) :
    restriction (affineGroundStructureModuleSheaf p) ((Opens.map g.base).monotone h)
      (affinePullbackStructureSectionTensor H V hV (a ⊗ₜ[K] x)) =
        affinePullbackStructureSectionTensor H W hW
          (a ⊗ₜ[K] restriction (affineGroundStructureModuleSheaf q) h x) := by
  have hs := affinePullbackStructureSectionTensor_naturality H hV hW h (a ⊗ₜ[K] x)
  simp only [AlgebraTensorModule.lTensor_tmul] at hs
  exact hs

private lemma inf₀ (j k l : Fin n) : CechTripleOpen U j k l ≤ U j ⊓ U k := inf_le_left
private lemma inf₁ (j k l : Fin n) : CechTripleOpen U j k l ≤ U k ⊓ U l :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right
private lemma inf₂ (j k l : Fin n) : CechTripleOpen U j k l ≤ U j ⊓ U l :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- Scalar extension intertwines the actual differences of local sections. -/
theorem affinePullbackCech_zeroDifferential
    (z : L ⊗[K] (∀ j, (affineGroundStructureModuleSheaf q).obj.obj (op (U j)))) :
    affinePullbackCechDegreeOne H U hU
      (AlgebraTensorModule.lTensor L L
        (affineOpenCoverZeroCochainDifferential (affineGroundStructureModuleSheaf q) U) z) =
      affineOpenCoverZeroCochainDifferential (affineGroundStructureModuleSheaf p) (affinePulledCover (g := g) U)
        (affinePullbackCechDegreeZero H U hU z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    funext j k
    rw [AlgebraTensorModule.lTensor_tmul, affinePullbackCechDegreeOne_tmul]
    let F := affineGroundStructureModuleSheaf q
    let G := affineGroundStructureModuleSheaf p
    let h := (hU j).inf (hU k)
    change affinePullbackStructureSectionTensor H (U j ⊓ U k) h
      (a ⊗ₜ[K] (restriction F inf_le_left (s j) - restriction F inf_le_right (s k))) =
      restriction G inf_le_left (affinePullbackCechDegreeZero H U hU (a ⊗ₜ[K] s) j) -
        restriction G inf_le_right (affinePullbackCechDegreeZero H U hU (a ⊗ₜ[K] s) k)
    rw [affinePullbackFiniteSectionProduct_tmul, affinePullbackFiniteSectionProduct_tmul]
    have hLeft := pulledRestriction_tmul H (hU j) h (inf_le_left : U j ⊓ U k ≤ U j) a (s j)
    have hRight := pulledRestriction_tmul H (hU k) h (inf_le_right : U j ⊓ U k ≤ U k) a (s k)
    simp only [tmul_sub, map_sub]
    exact (congrArg₂ (· - ·) hLeft hRight).symm

/-- Scalar extension intertwines the actual differential on triple intersections. -/
theorem affinePullbackCech_oneDifferential
    (z : L ⊗[K] (∀ j k, (affineGroundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k)))) :
    affinePullbackCechDegreeTwo H U hU
      (AlgebraTensorModule.lTensor L L
        (openCoverOneLinearDifferential (affineGroundStructureModuleSheaf q) U) z) =
      openCoverOneLinearDifferential (affineGroundStructureModuleSheaf p) (affinePulledCover (g := g) U)
        (affinePullbackCechDegreeOne H U hU z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    funext j k l
    rw [AlgebraTensorModule.lTensor_tmul, affinePullbackCechDegreeTwo_tmul]
    let F := affineGroundStructureModuleSheaf q
    let G := affineGroundStructureModuleSheaf p
    let V := affinePulledCover (g := g) U
    let h := ((hU j).inf (hU k)).inf (hU l)
    change affinePullbackStructureSectionTensor H (CechTripleOpen U j k l) h
       (a ⊗ₜ[K] (restriction F (inf₀ U j k l) (s j k) +
          restriction F (inf₁ U j k l) (s k l) -
          restriction F (inf₂ U j k l) (s j l))) =
      restriction G (inf₀ V j k l) (affinePullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) j k) +
        restriction G (inf₁ V j k l) (affinePullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) k l) -
        restriction G (inf₂ V j k l) (affinePullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) j l)
    rw [affinePullbackCechDegreeOne_tmul, affinePullbackCechDegreeOne_tmul,
      affinePullbackCechDegreeOne_tmul]
    have h₀ := pulledRestriction_tmul H ((hU j).inf (hU k)) h (inf₀ U j k l) a (s j k)
    have h₁ := pulledRestriction_tmul H ((hU k).inf (hU l)) h (inf₁ U j k l) a (s k l)
    have h₂ := pulledRestriction_tmul H ((hU j).inf (hU l)) h (inf₂ U j k l) a (s j l)
    simp only [tmul_add, tmul_sub, map_add, map_sub]
    exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) h₀ h₁) h₂).symm

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))

private abbrev openCoverCocycleKerEquiv {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  LinearEquiv.ofEq _ _ (openCoverOneCocycleSubmodule_eq_ker F V)

private abbrev openCoverKernelDifferential {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  (openCoverCocycleKerEquiv F V).toLinearMap.comp (openCoverZeroLinearDifferential F V)

private abbrev openCoverCechKernelQuotient {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  (LinearMap.ker (openCoverOneLinearDifferential F V)) ⧸
    LinearMap.range (openCoverKernelDifferential F V)

private def openCoverCechKernelQuotientEquiv {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :
    OpenCoverLinearCechH1 F V ≃ₗ[E] openCoverCechKernelQuotient F V :=
  Submodule.Quotient.equiv _ _ (openCoverCocycleKerEquiv F V) (LinearMap.range_comp _ _).symm

variable [Module.Flat K L]

private theorem tensorCocycleCoboundary_val (F : TopCat.Sheaf (ModuleCat.{u} K) X)
    (x : L ⊗[K] (∀ j, F.obj.obj (op (U j)))) :
    (tensorCocycleCoboundary (L := L) (openCoverOneLinearDifferential F U)
      (openCoverKernelDifferential F U) x).val =
      AlgebraTensorModule.lTensor L L (affineOpenCoverZeroCochainDifferential F U) x := by
  let d := openCoverOneLinearDifferential F U
  let c := openCoverKernelDifferential F U
  change (LinearMap.tensorKer L L d (AlgebraTensorModule.lTensor L L c x)).val = _
  rw [LinearMap.tensorKer_coe, ← AlgebraTensorModule.coe_lTensor (A := L)]
  change (AlgebraTensorModule.lTensor L L (LinearMap.ker d).subtype)
      (AlgebraTensorModule.lTensor L L c x) = _
  rw [← LinearMap.comp_apply, ← AlgebraTensorModule.lTensor_comp]
  rfl

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- The finite affine Čech one-cohomology of actual sections commutes with flat scalar extension. -/
def affinePullbackLinearCechH1 :
    (L ⊗[K] OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf q) U) ≃ₗ[L]
      OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf p) (affinePulledCover (g := g) U) := by
  let F := affineGroundStructureModuleSheaf q
  let G := affineGroundStructureModuleSheaf p
  let V := affinePulledCover (g := g) U
  let d := openCoverOneLinearDifferential F U
  let d' := openCoverOneLinearDifferential G V
  let c := openCoverKernelDifferential F U
  let c' := openCoverKernelDifferential G V
  let f := flatTensorCocycleQuotient (L := L) d c
  let e₀ := affinePullbackCechDegreeZero H U hU
  let e₁ := affinePullbackCechDegreeOne H U hU
  let e₂ := affinePullbackCechDegreeTwo H U hU
  let E := openCoverCechKernelQuotientEquiv F U
  let E' := openCoverCechKernelQuotientEquiv G V
  have hc (z : L ⊗[K] (∀ j, F.obj.obj (op (U j)))) :
      e₁ (tensorCocycleCoboundary (L := L) d c z).val = (c' (e₀ z)).val := by
    rw [tensorCocycleCoboundary_val U F]
    exact affinePullbackCech_zeroDifferential H U hU z
  have hd (z : L ⊗[K] (∀ j k, F.obj.obj (op (U j ⊓ U k)))) :
      d' (e₁ z) = e₂ (AlgebraTensorModule.lTensor L L d z) :=
    (affinePullbackCech_oneDifferential H U hU z).symm
  let t := cocycleQuotientCongr (AlgebraTensorModule.lTensor L L d) d'
    (tensorCocycleCoboundary (L := L) d c) c' e₀ e₁ e₂ hc hd
  exact ((AlgebraTensorModule.congr (LinearEquiv.refl L L) E).trans (f.trans t)).trans E'.symm

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

private abbrev affineOpenChart {Z : Scheme.{u}} {V : Z.Opens} (hV : IsAffineOpen V) :
    Spec Γ(Z, V) ⟶ Z := hV.isoSpec.inv ≫ V.ι

private theorem affineOpenChart_opensRange {Z : Scheme.{u}} {V : Z.Opens} (hV : IsAffineOpen V) :
    (affineOpenChart hV).opensRange = V := by
  change (hV.isoSpec.inv ≫ V.ι).opensRange = V
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- The finite affine open-cover comparison for the actual affine coefficients. -/
def finiteAffineOpensCechEquivNativeH1 {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (r : Z ⟶ Spec (CommRingCat.of E)) {n : ℕ} (V : Fin n → Z.Opens)
    (hV : ∀ j, IsAffineOpen (V j)) (hCover : iSup V = ⊤) :
    OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf r) V ≃ₗ[E] nativeAffineStructureCohomology r 1 := by
  let f j := affineOpenChart (hV j)
  have h : (fun j => (f j).opensRange) = V := funext fun j => affineOpenChart_opensRange (hV j)
  have h' : iSup (fun j => (f j).opensRange) = ⊤ := by rw [h]; exact hCover
  rw [← h]
  exact finiteAffineCoverCechEquivAffineStructureH1 r (fun j => Γ(Z, V j)) f h'

include H

variable [Module.Flat K L]

/-- Flat scalar extension of the original native H¹ on an actual finite affine cover. -/
def nativeStructureH1_affineFlatChange_of_finiteAffineCover
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j)) (hCover : iSup U = ⊤) :
    (L ⊗[K] nativeAffineStructureCohomology q 1) ≃ₗ[L] nativeAffineStructureCohomology p 1 := by
  letI : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hgCover : iSup (affinePulledCover (g := g) U) = ⊤ := by
    change (⨆ j, (Opens.map g.base).obj (U j)) = ⊤
    exact (Opens.map_iSup g.base U).symm.trans (by rw [hCover, Opens.map_top])
  let E := finiteAffineOpensCechEquivNativeH1 q U hU hCover
  let E' := finiteAffineOpensCechEquivNativeH1 p (affinePulledCover (g := g) U)
    (fun j => (hU j).preimage g) hgCover
  exact ((AlgebraTensorModule.congr (LinearEquiv.refl L L) E.symm).trans
    (affinePullbackLinearCechH1 H U hU)).trans E'

/-- Native structural cohomology after changing the affine ground ring of a compact separated scheme. -/
def nativeStructureH1_affineFlatChange
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] :
    (L ⊗[K] nativeAffineStructureCohomology q 1) ≃ₗ[L] nativeAffineStructureCohomology p 1 := by
  let A := X.affineCover.finiteSubcover
  let e := (Fintype.equivFin A.I₀).symm
  let U (j : Fin (Fintype.card A.I₀)) := (A.f (e j)).opensRange
  have hU (j : Fin (Fintype.card A.I₀)) : IsAffineOpen (U j) := by
    let : IsAffine (A.X (e j)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (e j))
  have hCover : iSup U = ⊤ :=
    (e.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  exact nativeStructureH1_affineFlatChange_of_finiteAffineCover H U hU hCover

end WP.AlgebraicGeometry.CurveGenus
