import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionCechDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantRecovery

/-! Restricting the original affine ground through an étale map carries
the actual descended nodal line along the literal tensor square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry Algebra.TensorProduct CategoryTheory TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C B T : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra A B] [Algebra A T] [Algebra R B] [Algebra R T]
  [IsScalarTower R A B] [IsScalarTower R A T] [Algebra.Etale A B] [Algebra.Etale A T]

local notation "Bₜ" => T ⊗[A] B
local notation "P" => B ⊗[A] B
local notation "Pₜ" => Bₜ ⊗[T] Bₜ

private abbrev step : B →ₐ[A] Bₜ := Algebra.TensorProduct.includeRight (R := A)
private abbrev left (E F : Type) [CommRing E] [CommRing F] [Algebra E F] :
    F →ₐ[E] F ⊗[E] F := Algebra.TensorProduct.includeLeft (R := E) (S := E)
private abbrev right (E F : Type) [CommRing E] [CommRing F] [Algebra E F] :
    F →ₐ[E] F ⊗[E] F := Algebra.TensorProduct.includeRight (R := E)

private theorem step_etale : (step (A := A) (B := B) (T := T)).toRingHom.Etale := by
  let : Algebra.Etale A Bₜ := Algebra.Etale.comp A T Bₜ
  exact actualEtaleAlgHom_of_etale (step (A := A) (B := B) (T := T))

private theorem refine_congr {M N : Type} [CommRing M] [CommRing N] [Algebra R M] [Algebra R N]
    (c : ActualAffineRelativeNodeChartMaps R C M) {f g : M →ₐ[R] N}
    (hf : f.toRingHom.Etale) (hg : g.toRingHom.Etale) (h : f = g) :
    c.refine f hf = c.refine g hg := by
  cases h
  rfl

/-- The original chart restricts through the literal tensor extension
on the affine ground. -/
def actualEtaleNodeAdjunction_baseChangedChart (c : ActualAffineRelativeNodeChartMaps R C B) :
    ActualAffineRelativeNodeChartMaps R C Bₜ :=
  c.refine ((step (A := A) (B := B) (T := T)).restrictScalars R) step_etale

/-- The actual chart unit restricts along the literal tensor-pair base change. -/
theorem actualEtaleNodeAdjunctionCechUnit_baseChange (c : ActualAffineRelativeNodeChartMaps R C B) :
    Units.map (affineCechPairBaseChange A B T).toMonoidHom (actualEtaleNodeAdjunctionCechUnit (A := A) c) =
      actualEtaleNodeAdjunctionCechUnit (A := T) (actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) c) := by
  let q : P →ₐ[A] Pₜ := affineCechPairBaseChange A B T
  let i : B →ₐ[A] Bₜ := step
  let l : B →ₐ[A] P := left A B
  let r : B →ₐ[A] P := right A B
  let lT : Bₜ →ₐ[T] Pₜ := left T Bₜ
  let rT : Bₜ →ₐ[T] Pₜ := right T Bₜ
  let : Algebra.Etale A P := actualEtaleAffineCechPair_etale A B
  let : Algebra.Etale T Pₜ := actualEtaleAffineCechPair_etale T Bₜ
  let : Algebra.Etale A Pₜ := Algebra.Etale.comp A T Pₜ
  let qR : P →ₐ[R] Pₜ := q.restrictScalars R
  let iR : B →ₐ[R] Bₜ := i.restrictScalars R
  let lR : B →ₐ[R] P := l.restrictScalars R
  let rR : B →ₐ[R] P := r.restrictScalars R
  let lTR : Bₜ →ₐ[R] Pₜ := lT.restrictScalars R
  let rTR : Bₜ →ₐ[R] Pₜ := rT.restrictScalars R
  let cL := c.refine lR (actualEtaleAlgHom_of_etale l)
  let cR := c.refine rR (actualEtaleAlgHom_of_etale r)
  let cT := actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) c
  have hL : qR.comp lR = lTR.comp iR := by
    apply AlgHom.ext
    intro b
    change q (l b) = lT (i b)
    simp [q, l, lT, i, affineCechPairBaseChange, Algebra.TensorProduct.one_def]
  have hR : qR.comp rR = rTR.comp iR := by
    apply AlgHom.ext
    intro b
    change q (r b) = rT (i b)
    simp [q, r, rT, i, affineCechPairBaseChange, Algebra.TensorProduct.one_def]
  have hq : qR.toRingHom.Etale := actualEtaleAlgHom_of_etale q
  have hl : (cL.refine qR hq) = cT.refine lTR (actualEtaleAlgHom_of_etale lT) := by
    have hl₀ := actualEtaleAlgHom_of_etale l
    have hl₁ := actualEtaleAlgHom_of_etale lT
    have hLeft : (qR.comp lR).toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _ hl₀ hq
    have hRight : (lTR.comp iR).toRingHom.Etale :=
      RingHom.Etale.stableUnderComposition _ _ step_etale hl₁
    change (c.refine lR _).refine qR hq = (c.refine iR step_etale).refine lTR _
    rw [c.refine_comp lR qR hl₀ hq hLeft, c.refine_comp iR lTR step_etale hl₁ hRight]
    exact refine_congr c hLeft hRight hL
  have hr : (cR.refine qR hq) = cT.refine rTR (actualEtaleAlgHom_of_etale rT) := by
    have hr₀ := actualEtaleAlgHom_of_etale r
    have hr₁ := actualEtaleAlgHom_of_etale rT
    have hLeft : (qR.comp rR).toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _ hr₀ hq
    have hRight : (rTR.comp iR).toRingHom.Etale :=
      RingHom.Etale.stableUnderComposition _ _ step_etale hr₁
    change (c.refine rR _).refine qR hq = (c.refine iR step_etale).refine rTR _
    rw [c.refine_comp rR qR hr₀ hq hLeft, c.refine_comp iR rTR step_etale hr₁ hRight]
    exact refine_congr c hLeft hRight hR
  have h := cL.frameUnit_refine cR qR hq
  rw [hl, hr] at h
  exact h

variable [Module.FaithfullyFlat A B]

/-- Pullback of the actual descended node sheaf to a new affine ground
is the node sheaf descended on the exact base-changed cover. -/
def actualEtaleNodeAdjunctionCechSheaf_baseChange (c : ActualAffineRelativeNodeChartMaps R C B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A T)))).obj
      (actualEtaleNodeAdjunctionCechSheaf (A := A) c) ≅
        actualEtaleNodeAdjunctionCechSheaf (A := T) (actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) c) := by
  let : Module.Flat A T := inferInstance
  let cT := actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) c
  let u := actualEtaleNodeAdjunctionCechUnit (A := A) c
  let uT := actualEtaleNodeAdjunctionCechUnit (A := T) cT
  let a := CommRingCat.ofHom (algebraMap A T)
  let L := recoveredAffineLineOfCechUnit u (actualEtaleNodeAdjunctionCechUnit_diag c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle c)
  let Lₜ := recoveredAffineLineOfCechUnit uT (actualEtaleNodeAdjunctionCechUnit_diag cT)
    (actualEtaleNodeAdjunctionCechUnit_cocycle cT)
  have h := recoveredAffineLineOfCechUnit_flatBaseChange u (actualEtaleNodeAdjunctionCechUnit_diag c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle c) T
  dsimp only at h
  rw [actualEtaleNodeAdjunctionCechUnit_baseChange c] at h
  let e : T ⊗[A] L ≃ₗ[T] Lₜ :=
    h (actualEtaleNodeAdjunctionCechUnit_diag cT) (actualEtaleNodeAdjunctionCechUnit_cocycle cT)
  let e' : (ModuleCat.extendScalars a.hom).obj L ≅ Lₜ :=
    eqToIso (affineCoefficientExtension_obj (S := T) L) ≪≫ e.toModuleIso
  exact (MarkedCurves.affineAssociatedModuleBaseChangeIso a).app L ≪≫ (tilde.functor (CommRingCat.of T)).mapIso e'

end WP.AlgebraicGeometry.UniversalSmoothing
