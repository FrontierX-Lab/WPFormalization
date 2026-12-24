import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicBaseChange
import Papers.WP.Proof.Geometry.ActualIntrinsicCommonFrameMatching

/-! Compatibility of the actual ordered marking ideal with compositions
of exact isomorphisms of the original stable families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B : Scheme.{0}} {g n : ℕ} {F H J : StableMarkedCurveFamily B g n}

private abbrev inc (T : StableMarkedCurveFamily B g n) :=
  (actualStableMarkingDivisorIdeal T).subschemeι

private def onDivisor
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) :=
  (actualStableMarkingDivisor_familyIso a).hom ≫ pullback.snd a.iso.hom (inc F)

private theorem onDivisor_comm
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) :
    inc H ≫ a.iso.hom = onDivisor a ≫ inc F := by
  let E := actualStableMarkingDivisor_familyIso a
  have h : E.hom ≫ pullback.fst a.iso.hom (inc F) = inc H :=
    actualStableMarkingDivisor_familyIso_fst a
  change inc H ≫ a.iso.hom = (E.hom ≫ pullback.snd a.iso.hom (inc F)) ≫ inc F
  rw [← h, Category.assoc, Category.assoc, pullback.condition]

variable (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (b : MarkedFamilyIso J.prestable.projection H.prestable.projection
    J.prestable.marks H.prestable.marks)

private theorem onDivisor_comp : onDivisor (b.trans a) = onDivisor b ≫ onDivisor a := by
  apply (cancel_mono (inc F)).mp
  rw [← onDivisor_comm, Category.assoc, ← onDivisor_comm, ← Category.assoc, ← onDivisor_comm]
  exact Category.assoc _ _ _ |>.symm

set_option maxHeartbeats 550000 in
-- The morphisms are the kernel comparisons of the actual whole marking inclusions.
/-- The pullback isomorphisms of the actual ordered marking ideals compose
along exact isomorphisms of the original stable families. -/
theorem actualStableMarkingIdealModule_familyIso_comp :
    (Scheme.Modules.pullback b.iso.hom).mapIso (actualStableMarkingIdealModule_familyIso a) ≪≫
      actualStableMarkingIdealModule_familyIso b =
    (Scheme.Modules.pullbackComp b.iso.hom a.iso.hom).app (actualStableMarkingIdealModule F) ≪≫
      actualStableMarkingIdealModule_familyIso (b.trans a) := by
  let p := a.iso.hom
  let t := b.iso.hom
  let q := onDivisor a
  let r := onDivisor b
  let h := onDivisor_comm a
  let w := onDivisor_comm b
  let hw := compositeSquare (inc F) (inc H) (inc J) p q h t r w
  let e := (Scheme.Modules.pullbackComp t p).app (ideal (inc F))
  let u := (Scheme.Modules.pullback t).map (beta (inc F) (inc H) p q h) ≫
    beta (inc H) (inc J) t r w
  have hβ : e.inv ≫ u = beta (inc F) (inc J) (t ≫ p) (r ≫ q) hw :=
    beta_comp (inc F) (inc H) (inc J) p q h t r w
  have hq : onDivisor (b.trans a) = r ≫ q := onDivisor_comp a b
  have hc : beta (inc F) (inc J) (t ≫ p) (onDivisor (b.trans a))
      (onDivisor_comm (b.trans a)) = beta (inc F) (inc J) (t ≫ p) (r ≫ q) hw := by
    congr 1
  apply Iso.ext
  change u = e.hom ≫ beta (inc F) (inc J) (t ≫ p)
    (onDivisor (b.trans a)) (onDivisor_comm (b.trans a))
  rw [hc, ← hβ, Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
