import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeCoverPairBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeTransitionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionCechDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechCocycleBaseChange

/-! The original affine node descent cocycle on the actual base-changed
cover is the scalar extension of the actual original cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Algebra
namespace WP.AlgebraicGeometry.UniversalSmoothing

open ActualAffineRelativeNodeChartMaps

variable {R S B T : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing T]
  [Algebra R S] [Algebra R B] [Algebra R T]

attribute [local instance] affineRelativeCoverBaseChangeAlgebra

private theorem changedRefinementEtale (ρ : B →ₐ[R] T) (hρ : ρ.toRingHom.Etale) :
    (ActualAffineRelativeNodeChartMaps.baseChangeRefinementMap (S := S) ρ).toRingHom.Etale := by
  let : Algebra B T := ρ.toRingHom.toAlgebra
  let : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
  exact affineRelativeCoverBaseChangeMap_etale R S B T hρ

variable {A C : Type} [CommRing A] [CommRing C]
  [Algebra R A] [Algebra A B] [IsScalarTower R A B] [Algebra.Etale A B]

local notation "SA" => S ⊗[R] A
local notation "SB" => S ⊗[R] B
local notation "Pair" => B ⊗[A] B
local notation "PairS" => SB ⊗[SA] SB

private instance changedCoverGroundTower (D : Type) [CommRing D] [Algebra R D]
    [Algebra A D] [IsScalarTower R A D] : IsScalarTower S SA (S ⊗[R] D) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    change s ⊗ₜ[R] (1 : D) = affineRelativeCoverBaseChangeMap R S A D (s ⊗ₜ[R] (1 : A))
    rw [affineRelativeCoverBaseChangeMap_tmul, map_one]

local instance : Algebra.Etale SA SB :=
  RingHom.etale_algebraMap.mp
    (affineRelativeCoverBaseChangeMap_etale R S A B (RingHom.etale_algebraMap.mpr inferInstance))

local instance : Algebra.Etale A Pair := actualEtaleAffineCechPair_etale A B
local instance : Algebra.Etale SA PairS := actualEtaleAffineCechPair_etale SA SB

private abbrev p₁ : B →ₐ[A] Pair := Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev p₂ : B →ₐ[A] Pair := Algebra.TensorProduct.includeRight (R := A)
private abbrev q₁ : SB →ₐ[SA] PairS := Algebra.TensorProduct.includeLeft (R := SA) (S := SA)
private abbrev q₂ : SB →ₐ[SA] PairS := Algebra.TensorProduct.includeRight (R := SA)

private abbrev ePair := affineRelativePairBaseChangeEquiv A B R S

private def pairAfterChange : S ⊗[R] Pair →ₐ[S] PairS :=
  (ePair (R := R) (S := S) (A := A) (B := B)).toAlgHom.restrictScalars S

omit [Algebra.Etale A B] in
private theorem pairAfterChange_etale :
    (pairAfterChange (R := R) (S := S) (A := A) (B := B)).toRingHom.Etale :=
  RingHom.Etale.of_bijective (ePair (R := R) (S := S) (A := A) (B := B)).bijective

omit [Algebra.Etale A B] in
private theorem pairAfterChange_left :
    (pairAfterChange (R := R) (S := S) (A := A) (B := B)).comp
      (baseChangeRefinementMap (R := R) (S := S) (B := B) (T := Pair)
        ((p₁ (A := A) (B := B)).restrictScalars R)) =
      (q₁ (A := A) (R := R) (S := S) (B := B)).restrictScalars S := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s b => exact affineRelativePairBaseChangeEquiv_left A B R S s b
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra.Etale A B] in
private theorem pairAfterChange_right :
    (pairAfterChange (R := R) (S := S) (A := A) (B := B)).comp
      (baseChangeRefinementMap (R := R) (S := S) (B := B) (T := Pair)
        ((p₂ (A := A) (B := B)).restrictScalars R)) =
      (q₂ (A := A) (R := R) (S := S) (B := B)).restrictScalars S := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s b => exact affineRelativePairBaseChangeEquiv_right A B R S s b
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem refine_congr_local {C' D E : Type} [CommRing C'] [CommRing D] [CommRing E]
    [Algebra S D] [Algebra S E] (c : ActualAffineRelativeNodeChartMaps S C' D)
    {f g : D →ₐ[S] E} (hf : f.toRingHom.Etale) (hg : g.toRingHom.Etale) (h : f = g) :
    c.refine f hf = c.refine g hg := by
  cases h
  rfl

private theorem changedPairRefine (c : ActualAffineRelativeNodeChartMaps R C B)
    (p : B →ₐ[A] Pair) (q : SB →ₐ[SA] PairS)
    (h : (pairAfterChange (R := R) (S := S) (A := A) (B := B)).comp
      (baseChangeRefinementMap (R := R) (S := S) (B := B) (T := Pair)
        (p.restrictScalars R)) = q.restrictScalars S) :
    ((c.refine (p.restrictScalars R) (actualEtaleAlgHom_of_etale p)).baseChange S).refine
        pairAfterChange pairAfterChange_etale =
      (c.baseChange S).refine (q.restrictScalars S) (actualEtaleAlgHom_of_etale q) := by
  let pR := p.restrictScalars R
  let hp := actualEtaleAlgHom_of_etale p
  let pS := baseChangeRefinementMap (S := S) pR
  let hpS := changedRefinementEtale (S := S) pR hp
  let hq := actualEtaleAlgHom_of_etale q
  let hcomp := RingHom.Etale.stableUnderComposition _ _ hpS
    (pairAfterChange_etale (A := A) (R := R) (S := S) (B := B))
  rw [c.baseChange_refine pR hp hpS,
    (c.baseChange S).refine_comp pS pairAfterChange hpS pairAfterChange_etale hcomp]
  exact refine_congr_local (c.baseChange S) _ hq h

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private abbrev coverPairCongr :
    (SA ⊗[A] B) ⊗[SA] (SA ⊗[A] B) ≃ₐ[SA] PairS :=
  Algebra.TensorProduct.congr (affineRelativeCoverBaseChangeEquiv R S A B)
    (affineRelativeCoverBaseChangeEquiv R S A B)

set_option maxHeartbeats 1200000 in
-- Align the scalar action on both Čech factors and the changed node chart.
/-- On the exact changed cover the genuine node cocycle is the image
of the old cocycle along the actual relative scalar extension. -/
theorem actualEtaleNodeAdjunctionCechUnit_relativeBaseChange
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    Units.map (coverPairCongr (R := R) (S := S) (A := A) (B := B)).toMonoidHom
        (affineCechUnitBaseChange (T := SA) (actualEtaleNodeAdjunctionCechUnit (A := A) c)) =
      actualEtaleNodeAdjunctionCechUnit (A := SA) (c.baseChange S) := by
  let l := c.refine ((p₁ (A := A)).restrictScalars R)
    (actualEtaleAlgHom_of_etale (p₁ (A := A) (B := B)))
  let r := c.refine ((p₂ (A := A)).restrictScalars R)
    (actualEtaleAlgHom_of_etale (p₂ (A := A) (B := B)))
  have hl := changedPairRefine (S := S) c (p₁ (A := A) (B := B))
    (q₁ (A := A) (R := R) (S := S) (B := B)) pairAfterChange_left
  have hr := changedPairRefine (S := S) c (p₂ (A := A) (B := B))
    (q₂ (A := A) (R := R) (S := S) (B := B)) pairAfterChange_right
  have hn := l.frameUnit_baseChange r S
  have he := (l.baseChange S).frameUnit_refine (r.baseChange S) pairAfterChange
    pairAfterChange_etale
  rw [hl, hr] at he
  let q := pairAfterChange (R := R) (S := S) (A := A) (B := B)
  have hu := congrArg (Units.map q.toMonoidHom) hn
  have hv := congrArg Units.val (hu.trans he)
  apply Units.ext
  change coverPairCongr (affineCechPairBaseChange A B SA (l.frameUnit r : Pair)) = _
  rw [← affineRelativePairBaseChangeEquiv_one_tmul]
  exact hv

end WP.AlgebraicGeometry.UniversalSmoothing
