import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasTripleLimits

/-! The actual triple compatibility equations expressed on scalar
extensions of the initial triple intersections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves
namespace ActualAtlasSpans

variable {S T : Scheme.{0}} {J : Type} (P : ActualAtlasSpans S J) (s : T ⟶ S)

/-- First projection from the original scalar extension of a triple. -/
abbrev scalarTripleFirst (x : J × J × J) :=
  actualScalarChartMap s (P.overlapBase x.1 x.2.1) (P.tripleBaseAt x)
    (pullback.fst (P.inclusion x.1 x.2.1) (P.inclusion x.1 x.2.2)) rfl

/-- Second projection from the original scalar extension of a triple. -/
abbrev scalarTripleSecond (x : J × J × J) :=
  actualScalarChartMap s (P.overlapBase x.1 x.2.2) (P.tripleBaseAt x)
    (pullback.snd (P.inclusion x.1 x.2.1) (P.inclusion x.1 x.2.2))
    (P.tripleBase_eq_snd x.1 x.2.1 x.2.2).symm

variable {P s}

theorem scalarTripleMap_factor (x : J × J × J)
    (a : (P.baseChange s).tripleAt x ⟶ (P.baseChange s).tripleAt (rotate x))
    (h : a ≫ pullback.snd _ _ = pullback.fst _ _ ≫ (P.baseChange s).transition x.1 x.2.1) :
    P.scalarTripleMap s x a ≫ P.scalarTripleSecond s (rotate x) =
      P.scalarTripleFirst s x ≫ (P.baseChange s).transition x.1 x.2.1 := by
  have hR : P.scalarTripleSecond s (rotate x) =
      (P.baseChangeTripleIsoAt s (rotate x)).hom ≫ pullback.snd _ _ :=
    (P.baseChangeTripleIso_snd s _ _ _).symm
  have hL : P.scalarTripleFirst s x =
      (P.baseChangeTripleIsoAt s x).hom ≫ pullback.fst _ _ :=
    (P.baseChangeTripleIso_fst s _ _ _).symm
  rw [scalarTripleMap, Category.assoc, Category.assoc, hR, Iso.inv_hom_id_assoc,
    h, hL, Category.assoc]

theorem scalarTripleMap_cocycle
    (a : ∀ x, (P.baseChange s).tripleAt x ⟶ (P.baseChange s).tripleAt (rotate x))
    (h : ∀ x, a x ≫ a (rotate x) ≫ a (rotate (rotate x)) = 𝟙 _) (x : J × J × J) :
    P.scalarTripleMap s x (a x) ≫ P.scalarTripleMap s (rotate x) (a (rotate x)) ≫
      P.scalarTripleMap s (rotate (rotate x)) (a (rotate (rotate x))) = 𝟙 _ := by
  simp only [scalarTripleMap, Category.assoc, Iso.inv_hom_id_assoc]
  have H := congrArg (fun g ↦ (P.baseChangeTripleIsoAt s x).hom ≫ g ≫
    (P.baseChangeTripleIsoAt s x).inv) (h x)
  simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id] using H

/-- Transport converted triple maps back to the actual stage triples and
assemble a genuine scheme gluing datum. -/
def glueDataOfScalarTriples
    (a : ∀ x : J × J × J, pullback s (P.tripleBaseAt x) ⟶
      pullback s (P.tripleBaseAt (rotate x)))
    (hOpen : ∀ i, IsIso (P.inclusion i i))
    (hId : ∀ i, P.transition i i = 𝟙 _)
    (hFac : ∀ x, a x ≫ P.scalarTripleSecond s (rotate x) =
      P.scalarTripleFirst s x ≫ (P.baseChange s).transition x.1 x.2.1)
    (hCocycle : ∀ x, a x ≫ a (rotate x) ≫ a (rotate (rotate x)) = 𝟙 _) :
    Scheme.GlueData where
  J := J
  U := (P.baseChange s).chart
  V ij := (P.baseChange s).overlap ij.1 ij.2
  f := (P.baseChange s).inclusion
  f_id i := by
    exact (actualScalarChartMap_isPullback s (P.chartBase i) (P.overlapBase i i) (P.inclusion i i)
      (P.inclusion_ground i i)).isIso_fst_of_isIso (hOpen i)
  f_open := (P.baseChange s).inclusion_open
  t := (P.baseChange s).transition
  t_id i := by
    apply pullback.hom_ext
    · simp [baseChange]
    · simp [baseChange, hId i]
  t' i j k :=
    (P.baseChangeTripleIsoAt s (i, j, k)).inv ≫ a (i, j, k) ≫
      (P.baseChangeTripleIsoAt s (j, k, i)).hom
  t_fac i j k := by
    let x : J × J × J := (i, j, k)
    change ((P.baseChangeTripleIsoAt s x).inv ≫ a x ≫
      (P.baseChangeTripleIsoAt s (rotate x)).hom) ≫ pullback.snd _ _ = _
    simp only [Category.assoc, baseChangeTripleIsoAt, baseChangeTripleIso_snd, hFac]
    rw [← Category.assoc, show (P.baseChangeTripleIsoAt s x).inv ≫ P.scalarTripleFirst s x =
      pullback.fst _ _ by
        have h := congrArg ((P.baseChangeTripleIsoAt s x).inv ≫ ·)
          (P.baseChangeTripleIso_fst s x.1 x.2.1 x.2.2)
        simpa only [Iso.inv_hom_id_assoc] using h.symm]
  cocycle i j k := by
    let x : J × J × J := (i, j, k)
    change ((P.baseChangeTripleIsoAt s x).inv ≫ a x ≫
      (P.baseChangeTripleIsoAt s (rotate x)).hom) ≫
      ((P.baseChangeTripleIsoAt s (rotate x)).inv ≫ a (rotate x) ≫
        (P.baseChangeTripleIsoAt s (rotate (rotate x))).hom) ≫
      (P.baseChangeTripleIsoAt s (rotate (rotate x))).inv ≫ a (rotate (rotate x)) ≫
        (P.baseChangeTripleIsoAt s x).hom = 𝟙 _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have H := congrArg (fun g ↦ (P.baseChangeTripleIsoAt s x).inv ≫ g ≫
      (P.baseChangeTripleIsoAt s x).hom) (hCocycle x)
    simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using H

end ActualAtlasSpans
end WP.AlgebraicGeometry.MarkedCurves
