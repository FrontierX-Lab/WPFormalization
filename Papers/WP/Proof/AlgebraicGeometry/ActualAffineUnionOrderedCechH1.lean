import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechLastVertex
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections

/-! Degree-one exactness on a finite family whose original union is affine. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.AffineH1

set_option maxHeartbeats 1350000 in
-- The section modules are those of the same original opens, with affine ground scalars.
/-- Degree one in the actual ordered Čech complex is exact on any
finite family of opens with affine union, for a genuine quasi-coherent module. -/
theorem actualFiniteOrderedCech_exact_one_of_affine_union
    {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    (M : X.Modules) [M.IsQuasicoherent] {m : ℕ} (U : Fin m → X.Opens)
    (hAffine : IsAffineOpen (iSup U)) :
    let A := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U
    Function.Exact (fun x : A.X 0 => A.d 0 1 x) (fun x : A.X 1 => A.d 1 2 x) := by
  let F := (affineGroundModuleSheafFunctor q).obj M
  apply actualFiniteOrderedCechComplex_exact_of_unionRestriction F U 0
  let V : X.Opens := iSup U
  let C := V.toScheme
  let j := V.ι
  let W (i : Fin m) := j ⁻¹ᵁ U i
  let P := (j.isOpenEmbedding.sheafPullback (ModuleCat R)).obj F
  have hW : iSup W = ⊤ := by
    rw [show iSup W = j ⁻¹ᵁ V from (j.preimage_iSup U).symm, Scheme.Opens.ι_preimage_self]
  let : IsAffine C := hAffine
  let := structureHasExt C
  let M' := M.restrict j
  let S := (forgetCoefficients (J := Opens.grothendieckTopology C)).obj P
  let T := (SheafOfModules.toSheaf C.ringCatSheaf).obj M'
  let e : S ≅ T := (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  have hT : Subsingleton (T.H 1) := actualAffineModule_nativeH1_zero M'
  have hi : Function.LeftInverse (Sheaf.H.map e.inv 1) (Sheaf.H.map e.hom 1) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  have hS : Subsingleton (S.H 1) := ⟨fun x y => hi.injective (hT.elim _ _)⟩
  exact actualFiniteOrderedCech_exact_one_of_nativeH1_zero P W hW hS

end WP.AlgebraicGeometry.AffineH1
