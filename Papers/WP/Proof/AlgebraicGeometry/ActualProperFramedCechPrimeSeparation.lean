import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualProperFramedCechAdicSeparation
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Separation on the genuine Cartesian curve after reducing by a prime of the base. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M : X.Modules) {l : ℕ} (U : Fin l → X.Opens)

/-- Unit frames on the actual finite cover make the original module locally free. -/
theorem actualModule_locallyFree_of_finiteOpenFrames (hCover : iSup U = ⊤)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i))) :
    M.IsLocallyFree := by
  let e (i : Fin l) : SheafOfModules.free (R := X.ringCatSheaf.over (U i)) PUnit ≅
      M.over (U i) :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit (X.ringCatSheaf.over (U i))) ≪≫
      (F i).symm
  let d : SheafOfModules.LocalGeneratorsData M :=
    { I := Fin l
      X := U
      coversTop := (Opens.coversTop_iff X U).mpr hCover
      generators i := (SheafOfModules.free.generatingSections PUnit).ofEpi (e i).hom }
  have hd : d.IsLocallyFreeData := by
    constructor
    intro i
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (e i).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (e i).isIso_hom
  exact d.isLocallyFree

variable {R : Type} [CommRing R] [IsLocalRing R]

private theorem tensor_pow_membership {A B S : Type} [CommRing S] [Algebra R S]
    [IsLocalRing S] (hS : Function.Surjective (algebraMap R S))
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module S B]
    (u : (S ⊗[R] A) →ₗ[S] B) (n : ℕ) (z : S ⊗[R] A)
    (hz : z ∈ IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R (S ⊗[R] A))) :
    u z ∈ IsLocalRing.maximalIdeal S ^ n • (⊤ : Submodule S B) := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective _ hS, ← Ideal.map_pow]
  refine Submodule.smul_induction_on (p := fun y => u y ∈
    ((IsLocalRing.maximalIdeal R ^ n).map (algebraMap R S)) • (⊤ : Submodule S B)) hz ?_ ?_
  · intro r hr x _
    rw [← algebraMap_smul S r x, map_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

variable [IsNoetherianRing R] (q : X ⟶ Spec (CommRingCat.of R))

private abbrev C := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U

set_option maxHeartbeats 1800000 in
-- The differential is compared on the genuine inverse-image opens of the prime quotient.
/-- Every ordered degree-zero cycle over the literal quotient by a prime
which lies in every power of the original maximal ideal vanishes. -/
theorem actualProperFramedCech_quotientCycle_eq_zero_of_forall_pow [IsProper q]
    (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (I : Ideal R) [I.IsPrime] (z : (R ⧸ I) ⊗[R] (C M U q).X 0)
    (hz : ((C M U q).d 0 1).hom.lTensor (R ⧸ I) z = 0)
    (hpow : ∀ n : ℕ, z ∈ IsLocalRing.maximalIdeal R ^ n •
      (⊤ : Submodule R ((R ⧸ I) ⊗[R] (C M U q).X 0))) : z = 0 := by
  let S := R ⧸ I
  have hS : Function.Surjective (algebraMap R S) := Ideal.Quotient.mk_surjective
  let : IsLocalRing S := IsLocalRing.of_surjective' _ hS
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : M.IsLocallyFree := actualModule_locallyFree_of_finiteOpenFrames M U hCover F
  let b := Spec.algebraMap R S
  let g := pullback.fst q b
  let p := pullback.snd q b
  let H := IsPullback.of_hasPullback q b
  let : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let N := (Scheme.Modules.pullback g).obj M
  let V (i : Fin l) := g ⁻¹ᵁ U i
  let T := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor p).obj N) V
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor q p g H.w M N (𝟙 N) U j
  have hInj : Function.Injective (u 0) := by
    suffices Function.Bijective (u 0) from this.injective
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro s
    exact actualGroundPullbackSectionTensor_bijective_of_affine H M N (𝟙 N) _
      (IsAffineOpen.iInf (fun i => hAff (s.val i)))
  have hCycle : T.d 0 1 (u 0 z) = 0 := by
    have e := actualGroundPullbackOrderedCechTensor_differential q p g H.w M N (𝟙 N) U 0 z
    change u 1 (((C M U q).d 0 1).hom.lTensor S z) = T.d 0 1 (u 0 z) at e
    rw [← e, hz, map_zero]
  apply hInj
  rw [map_zero]
  exact actualProperFramedCechCycle_eq_zero_of_forall_pow p N V
    (g.iSup_preimage_eq_top hCover) (fun i => (hAff i).preimage g)
    (actualRankOneFrame_pullback U F g (Iso.refl N) hCover) (u 0 z) hCycle
    (fun n => tensor_pow_membership hS (u 0) n z (hpow n))

end WP.AlgebraicGeometry.MarkedCurves
