import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLaurentConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero

/-! The r omitted Laurent coefficients compute the genuine first structure
cohomology of the curve with its original ground-field action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

open Laurent

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {C : Coordinates X} {m r : ℕ} (B : AffineFrame q C (weight m r) none)

private def opens (C : Coordinates X) : Bool → X.Opens
  | false => C.U
  | true => C.V

private abbrev sheaf (q : X ⟶ Spec (CommRingCat.of K)) :=
  (affineGroundModuleSheafFunctor q).obj (SheafOfModules.unit X.ringCatSheaf)

private abbrev target (q : X ⟶ Spec (CommRingCat.of K)) (C : Coordinates X) :=
  (sheaf q).obj.obj (op (C.U ⊓ C.V))

private abbrev diff (q : X ⟶ Spec (CommRingCat.of K)) (C : Coordinates X) :=
  actualTwoOpenDifference (sheaf q) (opens C)

private def comparison (q : X ⟶ Spec (CommRingCat.of K)) (C : Coordinates X) :
    (target q C ⧸ (diff q C).range) ≃ₗ[K] nativeStructureCohomology q 1 := by
  let e : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ SheafOfModules.unit X.ringCatSheaf :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit X.ringCatSheaf)
  let _ : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  have ha : ∀ b, IsAffineOpen (opens C b) := by
    rintro (_ | _)
    · exact C.affineU
    · exact C.affineV
  have hc : (⨆ i : Fin 2, opens C (decide (i = 1))) = ⊤ := by
    apply top_unique
    intro z _
    have hz : z ∈ C.U ⊔ C.V := C.cover.symm ▸ Opens.mem_top z
    exact hz.elim (fun h => Opens.mem_iSup.mpr ⟨0, h⟩) (fun h => Opens.mem_iSup.mpr ⟨1, h⟩)
  exact (actualTwoOpenCechQuotientEquivH1 (sheaf q) (opens C)).trans
    (actualAffineModuleCechH1LinearEquivNative q (SheafOfModules.unit X.ringCatSheaf)
      (fun i : Fin 2 => opens C (decide (i = 1))) (fun _ => ha _) hc)

include B in
private theorem overlap :
    ∃ w : target q C ≃ₗ[K] Coeff m r K,
      (diff q C).range.map w.toLinearMap = Plus m r K ⊔ Minus m r K := by
  let W := C.U ⊓ C.V
  let _ : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  obtain ⟨w, _, hu, hv⟩ := B.laurent
  let e : target q C ≃ₗ[K] Coeff m r K :=
    { toFun := fun a => w a
      invFun := fun x => w.symm x
      left_inv := fun a => w.left_inv a
      right_inv := fun x => w.right_inv x
      map_add' := fun a b => map_add w a b
      map_smul' := fun k a => by
        rw [RingHom.id_apply, affineGroundModuleSheafFunctor_smul]
        exact map_smul w k a }
  refine ⟨e, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, rfl⟩, rfl⟩
    change w (right C.U C.V y - left C.U C.V x) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ((hv _).mpr ⟨y, rfl⟩))
      (Submodule.mem_sup_left ((hu _).mpr ⟨x, rfl⟩))
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨x, rfl⟩ := (hu _).mp ha
    obtain ⟨y, rfl⟩ := (hv _).mp hb
    refine ⟨_, ⟨(-x, y), rfl⟩, ?_⟩
    change w (right C.U C.V y - left C.U C.V (-x)) = _
    rw [map_neg, sub_neg_eq_add, map_add, add_comm]

/-- No separatedness or prior genus hypothesis is needed for the original
two affine charts and their prescribed basic-open overlap. -/
def nativeH1 (B : AffineFrame q C (weight m r) none) :
    nativeStructureCohomology q 1 ≃ₗ[K] (Fin r → K) := by
  let w := Classical.choose B.overlap
  exact (comparison q C).symm.trans
    ((Submodule.Quotient.equiv _ _ w (Classical.choose_spec B.overlap)).trans
      (Laurent.quotient m r K))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame
