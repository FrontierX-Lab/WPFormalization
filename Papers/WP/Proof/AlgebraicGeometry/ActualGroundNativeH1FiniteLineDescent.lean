import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineNativeH1FromResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleCechBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Descend actual native first cohomology vanishing from the closed
fibre of a faithfully flat finite relative-line model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open TensorProduct
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R T : Type} [Field K] [CommRing R] [CommRing T] [IsLocalRing T]
    [Algebra R T] [Module.FaithfullyFlat R T]
    {ρ : Polynomial K →+* T} {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of T)} {v : Y ⟶ X}

omit [IsLocalRing T] in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 5400000 in
-- Faithful flatness reflects exactness at the first two ordered differentials.
private theorem nativeH1_zero_of_faithfullyFlat
    [QuasiCompact q] [IsSeparated q] (H : IsPullback v p q (Spec.algebraMap R T))
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules) [N.IsQuasicoherent]
    (e : (Scheme.Modules.pullback v).obj M ⟶ N) [IsIso e]
    (hN : Subsingleton (actualNativeAffineModuleCohomology p N 1)) :
    Subsingleton (actualNativeAffineModuleCohomology q M 1) := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : IsAffineHom v := MorphismProperty.of_isPullback H.flip inferInstance
  let A := X.affineCover.finiteSubcover
  let j := (Fintype.equivFin A.I₀).symm
  let U (i : Fin (Fintype.card A.I₀)) := (A.f (j i)).opensRange
  let V (i : Fin (Fintype.card A.I₀)) := v ⁻¹ᵁ U i
  have hAffine (i) : IsAffineOpen (U i) := by
    let : IsAffine (A.X (j i)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange _
  have hCover : iSup U = ⊤ :=
    (j.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  let F := (affineGroundModuleSheafFunctor q).obj M
  let G := (affineGroundModuleSheafFunctor p).obj N
  let C := actualFiniteOrderedCechComplex F U
  let D := actualFiniteOrderedCechComplex G V
  let L (b : ℕ) := actualGroundPullbackOrderedCechTensor q p v H.w M N e U b
  have hBij (b : ℕ) : Function.Bijective (L b) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro a
    exact actualGroundPullbackSectionTensor_bijective_of_affine H M N e _
      (IsAffineOpen.iInf (fun i => hAffine (a.val i)))
  let E (b : ℕ) := LinearEquiv.ofBijective (L b) (hBij b)
  let d (b : ℕ) := (C.d b (b + 1)).hom
  let d' (b : ℕ) := (D.d b (b + 1)).hom
  let δ (b : ℕ) := AlgebraTensorModule.lTensor T T (d b)
  have hCom (b : ℕ) : (d' b).comp (E b).toLinearMap = (E (b + 1)).toLinearMap.comp (δ b) := by
    ext x
    exact (actualGroundPullbackOrderedCechTensor_differential q p v H.w M N e U b x).symm
  let eD := actualFiniteOrderedCechHomologyOneEquivOpenCover G V ≪≫ₗ
    actualAffineModuleCechH1LinearEquivNative p N V
      (fun i => (hAffine i).preimage v) (v.iSup_preimage_eq_top hCover)
  have hDzero : IsZero (D.homology 1) :=
    ModuleCat.isZero_iff_subsingleton.mpr (eD.toEquiv.subsingleton_congr.mpr hN)
  have hD : D.ExactAt 1 := (D.exactAt_iff_isZero_homology 1).mpr hDzero
  have hExactD : Function.Exact (d' 0) (d' 1) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((D.exactAt_iff' 0 1 2 (by simp) (by simp)).mp hD)
  have hExactC : Function.Exact (d 0) (d 1) :=
    (Module.FaithfullyFlat.lTensor_exact_iff_exact R T (d 0) (d 1)).mp
      ((Function.Exact.iff_of_ladder_linearEquiv (hCom 0) (hCom 1)).mp hExactD)
  have hC : C.ExactAt 1 := (C.exactAt_iff' 0 1 2 (by simp) (by simp)).mpr
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hExactC)
  let eC := actualFiniteOrderedCechHomologyOneEquivOpenCover F U ≪≫ₗ
    actualAffineModuleCechH1LinearEquivNative q M U hAffine hCover
  exact eC.toEquiv.subsingleton_congr.mp (ModuleCat.isZero_iff_subsingleton.mp hC.isZero_homology)

set_option maxHeartbeats 2200000 in
-- Both cohomology comparisons carry the actual ground action.
/-- The original native H¹ vanishes whenever the original module becomes
framed on a finite relative-line model and its actual closed fibre has zero H¹. -/
theorem actualGroundNativeH1_zero_of_faithfullyFlat_finiteRelativeLine
    [QuasiCompact q] [IsSeparated q] (H : IsPullback v p q (Spec.algebraMap R T))
    (f : Y ⟶ Line K T ρ) [IsFinite f] (hf : f ≫ toBase K T ρ = p)
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules) [N.IsQuasicoherent]
    (e : (Scheme.Modules.pullback v).obj M ≅ N) {ι : Type} (U : ι → Y.Opens)
    (G : ∀ i, N.over (U i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) {Z : Scheme.{0}} {j : Z ⟶ Y}
    {r : Z ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField T))}
    (H₀ : IsPullback j r p (Spec.algebraMap T (IsLocalRing.ResidueField T)))
    (P : Z.Modules) [P.IsQuasicoherent] (E : (Scheme.Modules.pullback j).obj N ≅ P)
    (hP : Subsingleton (actualNativeAffineModuleCohomology r P 1)) :
    Subsingleton (actualNativeAffineModuleCohomology q M 1) := by
  have H' : IsPullback j r (f ≫ toBase K T ρ) (Spec.algebraMap T (IsLocalRing.ResidueField T)) := by
    rw [hf]
    exact H₀
  have hN := actualFiniteRelativeProjectiveLine_framedModule_nativeH1_zero_of_residue
    f N U G hU H' P E.hom hP
  change Subsingleton (actualNativeAffineModuleCohomology (f ≫ toBase K T ρ) N 1) at hN
  rw [hf] at hN
  exact nativeH1_zero_of_faithfullyFlat H M N e.hom hN

end WP.AlgebraicGeometry.MarkedCurves
