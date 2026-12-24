import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveRescaling
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian

/-! The pointed cusp is excluded by the original geometric finiteness of automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

set_option maxHeartbeats 1700000 in
-- The actual scalar comparison preserves the marked section on the same geometric fibre.
/-- An original stable one-point family over a characteristic-zero field cannot be
isomorphic over its original base and marked section to the pointed cuspidal short cubic. -/
theorem actualStableOnePoint_not_markedIso_cuspidal_overField {K : Type} [Field K] [CharZero K]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 1 1)
    (E : F.prestable.curve ≅ projectiveCurve K 0 0)
    (hBase : E.hom ≫ toBase K 0 0 = F.prestable.projection)
    (hMark : F.prestable.marks 0 ≫ E.hom = mark K 0 0) : False := by
  let L := AlgebraicClosure K
  let : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let G := cartesianStableFamily F b
  let μ (T : Type) [CommRing T] (a : T) (_ : Fin 1) := mark T a a
  let hμ (T : Type) [CommRing T] (a : T) (_ : Fin 1) := mark_section T a a
  let E₀ : MarkedFamilyIso F.prestable.projection (toBase K 0 0) F.prestable.marks (μ K 0) :=
    ⟨E, hBase, fun i => by
      have h : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hMark⟩
  let c := algebraMap K L (0 : K)
  let t := cartesianMarks (toBase K 0 0) b (μ K 0) (hμ K 0)
  let E₁ : MarkedFamilyIso (toBase L c c) (pullback.snd (toBase K 0 0) b) (μ L c) t :=
    ⟨projectiveCurveBaseChange K L 0 0, projectiveCurveBaseChange_toBase K L 0 0,
      fun _ => projectiveCurveBaseChange_mark K L 0 0⟩
  let E₂ : MarkedFamilyIso G.prestable.projection (toBase L c c) G.prestable.marks (μ L c) :=
    (E₀.cartesian b F.prestable.section_eq (hμ K 0)).trans E₁.symm
  have hc : c = 0 := map_zero _
  let CubicIso (a : L) :=
    MarkedFamilyIso G.prestable.projection (toBase L a a) G.prestable.marks (μ L a)
  let E₃ : CubicIso 0 := cast (congrArg CubicIso hc) E₂
  let : Finite (MarkedFamilyIso G.prestable.projection G.prestable.projection
      G.prestable.marks G.prestable.marks) := F.stable L b
  let P := toBase L 0 0
  let : Finite (MarkedFamilyIso P P (μ L 0) (μ L 0)) :=
    Finite.of_injective E₃.automorphismEquiv.symm E₃.automorphismEquiv.symm.injective
  let a (u : Lˣ) : MarkedFamilyIso P P (μ L 0) (μ L 0) :=
    ⟨cuspidalProjectiveRescale u, cuspidalProjectiveRescale_toBase u,
      fun _ => cuspidalProjectiveRescale_mark u⟩
  have ha : Function.Injective a := fun u v hu =>
    cuspidalProjectiveRescale_injective (congrArg (fun e => e.iso) hu)
  let : Finite Lˣ := Finite.of_injective a ha
  let u (m : ℕ) : Lˣ := Units.mk0 (m.succ : L) (Nat.cast_ne_zero.mpr m.succ_ne_zero)
  have hu : Function.Injective u := by
    intro i j h
    have hc' : (i.succ : L) = (j.succ : L) := congrArg (fun v : Lˣ => (v : L)) h
    exact Nat.succ.inj (Nat.cast_injective hc')
  let : Finite ℕ := Finite.of_injective u hu
  exact not_finite ℕ

end WP.AlgebraicGeometry.MarkedCurves
