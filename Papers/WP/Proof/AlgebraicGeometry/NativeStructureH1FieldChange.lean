import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionFieldChange
import Papers.WP.Proof.AlgebraicGeometry.LinearCocycleScalarExtension
import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1LinearComparison
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Extension of the actual ground field in native structure sheaf H¹ of a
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
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

abbrev pulledCover : Fin n → Y.Opens := fun i => g ⁻¹ᵁ U i

/-- The scalar extension of the actual degree-zero cochains. -/
abbrev fieldPullbackCechDegreeZero := fieldPullbackFiniteSectionProduct H U hU

/-- The scalar extension of the actual degree-one cochains. -/
def fieldPullbackCechDegreeOne :
    (L ⊗[K] (∀ j k, (groundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k)))) ≃ₗ[L]
      (∀ j k, (groundStructureModuleSheaf p).obj.obj (op (pulledCover (g := g) U j ⊓
        pulledCover (g := g) U k))) :=
  (TensorProduct.piRight K L L
    (fun j => ∀ k, (groundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k)))).trans
      (LinearEquiv.piCongrRight fun j =>
        fieldPullbackFiniteSectionProduct H (fun k => U j ⊓ U k) (fun k => (hU j).inf (hU k)))

/-- The scalar extension of the actual degree-two cochains. -/
def fieldPullbackCechDegreeTwo :
    (L ⊗[K] (∀ j k l, (groundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))) ≃ₗ[L]
      (∀ j k l, (groundStructureModuleSheaf p).obj.obj
        (op (CechTripleOpen (pulledCover (g := g) U) j k l))) :=
  (TensorProduct.piRight K L L
    (fun j => ∀ k l, (groundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))).trans
      (LinearEquiv.piCongrRight fun j =>
        (TensorProduct.piRight K L L
          (fun k => ∀ l,
            (groundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))).trans
            (LinearEquiv.piCongrRight fun k =>
              fieldPullbackFiniteSectionProduct H (CechTripleOpen U j k)
                (fun l => ((hU j).inf (hU k)).inf (hU l))))

@[simp]
theorem fieldPullbackCechDegreeOne_tmul (a : L)
    (s : ∀ j k, (groundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k))) (j k : Fin n) :
    fieldPullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) j k =
      fieldPullbackStructureSectionTensor H (U j ⊓ U k) ((hU j).inf (hU k))
        (a ⊗ₜ[K] s j k) := rfl

@[simp]
theorem fieldPullbackCechDegreeTwo_tmul (a : L)
    (s : ∀ j k l, (groundStructureModuleSheaf q).obj.obj (op (CechTripleOpen U j k l)))
    (j k l : Fin n) :
    fieldPullbackCechDegreeTwo H U hU (a ⊗ₜ[K] s) j k l =
      fieldPullbackStructureSectionTensor H (CechTripleOpen U j k l)
        (((hU j).inf (hU k)).inf (hU l)) (a ⊗ₜ[K] s j k l) := rfl

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))

/-- The original degree-zero differential with codomain in all one-cochains. -/
abbrev openCoverZeroCochainDifferential {E : Type u} [Field E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  (openCoverOneCocycleSubmodule F V).subtype.comp (openCoverZeroLinearDifferential F V)

private abbrev restriction {E : Type u} [Field E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) {V W : Z.Opens} (h : W ≤ V) :
    F.obj.obj (op V) →ₗ[E] F.obj.obj (op W) := (F.obj.map (homOfLE h).op).hom

private theorem pulledRestriction_tmul {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)
    (a : L) (x : (groundStructureModuleSheaf q).obj.obj (op V)) :
    restriction (groundStructureModuleSheaf p) ((Opens.map g.base).monotone h)
      (fieldPullbackStructureSectionTensor H V hV (a ⊗ₜ[K] x)) =
        fieldPullbackStructureSectionTensor H W hW
          (a ⊗ₜ[K] restriction (groundStructureModuleSheaf q) h x) := by
  have hs := fieldPullbackStructureSectionTensor_naturality H hV hW h (a ⊗ₜ[K] x)
  simp only [AlgebraTensorModule.lTensor_tmul] at hs
  exact hs

private lemma inf₀ (j k l : Fin n) : CechTripleOpen U j k l ≤ U j ⊓ U k := inf_le_left
private lemma inf₁ (j k l : Fin n) : CechTripleOpen U j k l ≤ U k ⊓ U l :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right
private lemma inf₂ (j k l : Fin n) : CechTripleOpen U j k l ≤ U j ⊓ U l :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- Scalar extension intertwines the actual differences of local sections. -/
theorem fieldPullbackCech_zeroDifferential
    (z : L ⊗[K] (∀ j, (groundStructureModuleSheaf q).obj.obj (op (U j)))) :
    fieldPullbackCechDegreeOne H U hU
      (AlgebraTensorModule.lTensor L L
        (openCoverZeroCochainDifferential (groundStructureModuleSheaf q) U) z) =
      openCoverZeroCochainDifferential (groundStructureModuleSheaf p) (pulledCover (g := g) U)
        (fieldPullbackCechDegreeZero H U hU z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    funext j k
    rw [AlgebraTensorModule.lTensor_tmul, fieldPullbackCechDegreeOne_tmul]
    let F := groundStructureModuleSheaf q
    let G := groundStructureModuleSheaf p
    let h := (hU j).inf (hU k)
    change fieldPullbackStructureSectionTensor H (U j ⊓ U k) h
      (a ⊗ₜ[K] (restriction F inf_le_left (s j) - restriction F inf_le_right (s k))) =
      restriction G inf_le_left (fieldPullbackCechDegreeZero H U hU (a ⊗ₜ[K] s) j) -
        restriction G inf_le_right (fieldPullbackCechDegreeZero H U hU (a ⊗ₜ[K] s) k)
    rw [fieldPullbackFiniteSectionProduct_tmul, fieldPullbackFiniteSectionProduct_tmul]
    have hLeft := pulledRestriction_tmul H (hU j) h (inf_le_left : U j ⊓ U k ≤ U j) a (s j)
    have hRight := pulledRestriction_tmul H (hU k) h (inf_le_right : U j ⊓ U k ≤ U k) a (s k)
    simp only [tmul_sub, map_sub]
    exact (congrArg₂ (· - ·) hLeft hRight).symm

/-- Scalar extension intertwines the actual differential on triple intersections. -/
theorem fieldPullbackCech_oneDifferential
    (z : L ⊗[K] (∀ j k, (groundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k)))) :
    fieldPullbackCechDegreeTwo H U hU
      (AlgebraTensorModule.lTensor L L
        (openCoverOneLinearDifferential (groundStructureModuleSheaf q) U) z) =
      openCoverOneLinearDifferential (groundStructureModuleSheaf p) (pulledCover (g := g) U)
        (fieldPullbackCechDegreeOne H U hU z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    funext j k l
    rw [AlgebraTensorModule.lTensor_tmul, fieldPullbackCechDegreeTwo_tmul]
    let F := groundStructureModuleSheaf q
    let G := groundStructureModuleSheaf p
    let V := pulledCover (g := g) U
    let h := ((hU j).inf (hU k)).inf (hU l)
    change fieldPullbackStructureSectionTensor H (CechTripleOpen U j k l) h
       (a ⊗ₜ[K] (restriction F (inf₀ U j k l) (s j k) +
          restriction F (inf₁ U j k l) (s k l) -
          restriction F (inf₂ U j k l) (s j l))) =
      restriction G (inf₀ V j k l) (fieldPullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) j k) +
        restriction G (inf₁ V j k l) (fieldPullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) k l) -
        restriction G (inf₂ V j k l) (fieldPullbackCechDegreeOne H U hU (a ⊗ₜ[K] s) j l)
    rw [fieldPullbackCechDegreeOne_tmul, fieldPullbackCechDegreeOne_tmul,
      fieldPullbackCechDegreeOne_tmul]
    have h₀ := pulledRestriction_tmul H ((hU j).inf (hU k)) h (inf₀ U j k l) a (s j k)
    have h₁ := pulledRestriction_tmul H ((hU k).inf (hU l)) h (inf₁ U j k l) a (s k l)
    have h₂ := pulledRestriction_tmul H ((hU j).inf (hU l)) h (inf₂ U j k l) a (s j l)
    simp only [tmul_add, tmul_sub, map_add, map_sub]
    exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) h₀ h₁) h₂).symm

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))

private abbrev openCoverCocycleKerEquiv {E : Type u} [Field E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  LinearEquiv.ofEq _ _ (openCoverOneCocycleSubmodule_eq_ker F V)

private abbrev openCoverKernelDifferential {E : Type u} [Field E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  (openCoverCocycleKerEquiv F V).toLinearMap.comp (openCoverZeroLinearDifferential F V)

private abbrev openCoverCechKernelQuotient {E : Type u} [Field E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :=
  (LinearMap.ker (openCoverOneLinearDifferential F V)) ⧸
    LinearMap.range (openCoverKernelDifferential F V)

private def openCoverCechKernelQuotientEquiv {E : Type u} [Field E] {Z : Scheme.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} E) Z) (V : Fin n → Z.Opens) :
    OpenCoverLinearCechH1 F V ≃ₗ[E] openCoverCechKernelQuotient F V :=
  Submodule.Quotient.equiv _ _ (openCoverCocycleKerEquiv F V) (LinearMap.range_comp _ _).symm

private theorem tensorCocycleCoboundary_val (F : TopCat.Sheaf (ModuleCat.{u} K) X)
    (x : L ⊗[K] (∀ j, F.obj.obj (op (U j)))) :
    (tensorCocycleCoboundary (L := L) (openCoverOneLinearDifferential F U)
      (openCoverKernelDifferential F U) x).val =
      AlgebraTensorModule.lTensor L L (openCoverZeroCochainDifferential F U) x := by
  let d := openCoverOneLinearDifferential F U
  let c := openCoverKernelDifferential F U
  change (LinearMap.tensorKer L L d (AlgebraTensorModule.lTensor L L c x)).val = _
  rw [LinearMap.tensorKer_coe, ← AlgebraTensorModule.coe_lTensor (A := L)]
  change (AlgebraTensorModule.lTensor L L (LinearMap.ker d).subtype)
      (AlgebraTensorModule.lTensor L L c x) = _
  rw [← LinearMap.comp_apply, ← AlgebraTensorModule.lTensor_comp]
  rfl

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- The finite affine Čech one-cohomology of actual sections commutes with field extension. -/
def fieldPullbackLinearCechH1 :
    (L ⊗[K] OpenCoverLinearCechH1 (groundStructureModuleSheaf q) U) ≃ₗ[L]
      OpenCoverLinearCechH1 (groundStructureModuleSheaf p) (pulledCover (g := g) U) := by
  let F := groundStructureModuleSheaf q
  let G := groundStructureModuleSheaf p
  let V := pulledCover (g := g) U
  let d := openCoverOneLinearDifferential F U
  let d' := openCoverOneLinearDifferential G V
  let c := openCoverKernelDifferential F U
  let c' := openCoverKernelDifferential G V
  let f := flatTensorCocycleQuotient (L := L) d c
  let e₀ := fieldPullbackCechDegreeZero H U hU
  let e₁ := fieldPullbackCechDegreeOne H U hU
  let e₂ := fieldPullbackCechDegreeTwo H U hU
  let E := openCoverCechKernelQuotientEquiv F U
  let E' := openCoverCechKernelQuotientEquiv G V
  have hc (z : L ⊗[K] (∀ j, F.obj.obj (op (U j)))) :
      e₁ (tensorCocycleCoboundary (L := L) d c z).val = (c' (e₀ z)).val := by
    rw [tensorCocycleCoboundary_val U F]
    exact fieldPullbackCech_zeroDifferential H U hU z
  have hd (z : L ⊗[K] (∀ j k, F.obj.obj (op (U j ⊓ U k)))) :
      d' (e₁ z) = e₂ (AlgebraTensorModule.lTensor L L d z) :=
    (fieldPullbackCech_oneDifferential H U hU z).symm
  let t := cocycleQuotientCongr (AlgebraTensorModule.lTensor L L d) d'
    (tensorCocycleCoboundary (L := L) d c) c' e₀ e₁ e₂ hc hd
  exact ((AlgebraTensorModule.congr (LinearEquiv.refl L L) E).trans (f.trans t)).trans E'.symm

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

private abbrev affineOpenChart {Z : Scheme.{u}} {V : Z.Opens} (hV : IsAffineOpen V) :
    Spec Γ(Z, V) ⟶ Z := hV.isoSpec.inv ≫ V.ι

private theorem affineOpenChart_opensRange {Z : Scheme.{u}} {V : Z.Opens} (hV : IsAffineOpen V) :
    (affineOpenChart hV).opensRange = V := by
  change (hV.isoSpec.inv ≫ V.ι).opensRange = V
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

private def finiteAffineOpensCechEquivNativeH1 {E : Type u} [Field E] {Z : Scheme.{u}}
    (r : Z ⟶ Spec (CommRingCat.of E)) {n : ℕ} (V : Fin n → Z.Opens)
    (hV : ∀ j, IsAffineOpen (V j)) (hCover : iSup V = ⊤) :
    OpenCoverLinearCechH1 (groundStructureModuleSheaf r) V ≃ₗ[E] nativeStructureCohomology r 1 := by
  let f j := affineOpenChart (hV j)
  have h : (fun j => (f j).opensRange) = V := funext fun j => affineOpenChart_opensRange (hV j)
  have h' : iSup (fun j => (f j).opensRange) = ⊤ := by rw [h]; exact hCover
  rw [← h]
  exact finiteAffineCoverCechLinearEquivStructureH1 r (fun j => Γ(Z, V j)) f h'

include H

/-- Field extension of the original native H¹ on an actual finite affine cover. -/
def nativeStructureH1_fieldChange_of_finiteAffineCover
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j)) (hCover : iSup U = ⊤) :
    (L ⊗[K] nativeStructureCohomology q 1) ≃ₗ[L] nativeStructureCohomology p 1 := by
  letI : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hgCover : iSup (pulledCover (g := g) U) = ⊤ := by
    change (⨆ j, (Opens.map g.base).obj (U j)) = ⊤
    exact (Opens.map_iSup g.base U).symm.trans (by rw [hCover, Opens.map_top])
  let E := finiteAffineOpensCechEquivNativeH1 q U hU hCover
  let E' := finiteAffineOpensCechEquivNativeH1 p (pulledCover (g := g) U)
    (fun j => (hU j).preimage g) hgCover
  exact ((AlgebraTensorModule.congr (LinearEquiv.refl L L) E.symm).trans
    (fieldPullbackLinearCechH1 H U hU)).trans E'

/-- Native structural cohomology after changing the ground field of a compact separated scheme. -/
def nativeStructureH1_fieldChange
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] :
    (L ⊗[K] nativeStructureCohomology q 1) ≃ₗ[L] nativeStructureCohomology p 1 := by
  let A := X.affineCover.finiteSubcover
  let e := (Fintype.equivFin A.I₀).symm
  let U (j : Fin (Fintype.card A.I₀)) := (A.f (e j)).opensRange
  have hU (j : Fin (Fintype.card A.I₀)) : IsAffineOpen (U j) := by
    let : IsAffine (A.X (e j)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (e j))
  have hCover : iSup U = ⊤ :=
    (e.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  exact nativeStructureH1_fieldChange_of_finiteAffineCover H U hU hCover

/-- The original geometric H¹ dimension is invariant under actual field extension. -/
theorem nativeStructureH1_finrank_fieldChange
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] :
    Module.finrank L (nativeStructureCohomology p 1) =
      Module.finrank K (nativeStructureCohomology q 1) :=
  (nativeStructureH1_fieldChange H).finrank_eq.symm.trans Module.finrank_baseChange

/-- Proper curves over the ground field satisfy the same comparison. -/
def properNativeStructureH1_fieldChange [IsProper q] :
    (L ⊗[K] nativeStructureCohomology q 1) ≃ₗ[L] nativeStructureCohomology p 1 := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  letI : X.IsSeparated := ⟨by
    rw [← terminal.comp_from q]
    infer_instance⟩
  exact nativeStructureH1_fieldChange H

/-- Finite-dimensionality of the original H¹ is preserved and reflected under field extension. -/
theorem nativeStructureH1_finite_fieldChange_iff
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] :
    Module.Finite L (nativeStructureCohomology p 1) ↔
      Module.Finite K (nativeStructureCohomology q 1) := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff]
  have hr := (nativeStructureH1_fieldChange H).rank_eq
  rw [Module.rank_baseChange, Cardinal.lift_id] at hr
  rw [← hr]

end WP.AlgebraicGeometry.CurveGenus
