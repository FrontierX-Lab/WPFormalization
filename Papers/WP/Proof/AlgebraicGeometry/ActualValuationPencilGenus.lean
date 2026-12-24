import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFreePencilCover

/-! Arithmetic genus via the free two-affine quotient after arbitrary field specialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

open Opposite TopologicalSpace TensorProduct Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus


variable {V : Type} [CommRing V] [Nontrivial V] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of V)}
    {K : Type} [Field K] [Algebra V K] {p : Y ⟶ Spec (CommRingCat.of K)}
    {i : Y ⟶ X} (h : IsPullback i p q (Spec.algebraMap V K))

include h in
theorem genus (U : Bool → X.Opens) (hU : iSup U = ⊤)
    (ha : ∀ i, IsAffineOpen (U i)) (hw : IsAffineOpen (U false ⊓ U true))
    [Module.Free V (HOne q U)] [Module.Finite V (HOne q U)] :
    Module.finrank K (nativeStructureCohomology p 1) = Module.finrank V (HOne q U) := by
  let : (unit X).IsQuasicoherent := unit_qc X
  let : (unit Y).IsQuasicoherent := unit_qc Y
  let W := fun i : Fin 2 => U (decide (i = 1))
  have hW : iSup W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨b,hb⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x)
    cases b
    · exact Opens.mem_iSup.mpr ⟨0,hb⟩
    · exact Opens.mem_iSup.mpr ⟨1,hb⟩
  let E := (actualTwoOpenCechQuotientEquivH1 (sheaf q) U).trans
    (actualAffineModuleCechH1LinearEquivNative q (unit X) W
      (fun i => ha (decide (i = 1))) hW)
  let e := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso i
  let G := actualGroundPullbackTwoOpenNativeH1Equiv h (unit X) (unit Y) e.hom U hU ha hw
  let D : K ⊗[V] (HOne q U) ≃ₗ[K] nativeStructureCohomology p 1 :=
    (AlgebraTensorModule.congr (LinearEquiv.refl K K) E).trans G
  exact D.finrank_eq.symm.trans Module.finrank_baseChange
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
