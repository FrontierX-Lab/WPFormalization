import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyClosedPlot
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g n)
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks


open AlgebraicGeometry.Scheme.IdealSheafData

def Ordinary (u : Point (T₀)) : Prop :=
  Smooth (pullback.snd (π₀) (u ≫ (π₀))) ∧ ∀ i, u ≠ (u ≫ (π₀)) ≫ (σ₀) i

theorem mark_eval [(T₀).IsSeparated] (i : Fin n)
    (U : (T₀).affineOpens) (s : Γ(T₀,U.val))
    (hs : ((σ₀) i).ker.ideal U = Ideal.span {s}) (y : Point U.val.toScheme) :
    complexPointEval y (U.val.topIso.inv s) = 0 ↔
      y ≫ U.val.ι = (y ≫ U.val.ι ≫ (π₀)) ≫ (σ₀) i := by
  let u := y ≫ U.val.ι
  have hu : ⊤ ≤ u ⁻¹ᵁ U.val := fun w _ => (y w).property
  let e := actualMarkedOpenEvaluation u U.val hu
  have he : u.ker.ideal U = RingHom.ker e := Deligne.MarkTest.evaluated_kernel u U hu
  have ee : complexPointEval y (U.val.topIso.inv s) = e s := by
    unfold e
    rw [actualMarkedOpenEvaluation_factorization _ _ hu y rfl]
    rfl
  rw [ee]
  change s ∈ RingHom.ker e ↔ _
  rw [← he,← Ideal.span_singleton_le_iff_mem,← hs]
  have _ := stableMarked_section_isClosedImmersion C i
  constructor
  · intro h
    have hl := Deligne.MarkTest.kernel u hu ((σ₀) i).ker h
    let b := IsClosedImmersion.lift ((σ₀) i) u hl
    have hb : b ≫ (σ₀) i = u := IsClosedImmersion.lift_fac _ _ _
    rw [← Category.assoc y]
    change u = (u ≫ (π₀)) ≫ (σ₀) i
    rw [← hb,Category.assoc b,C.prestable.section_eq,Category.comp_id]
  · intro h
    apply ideal_mono
    exact (Scheme.Hom.le_ker_comp (y ≫ U.val.ι ≫ (π₀)) ((σ₀) i)).trans_eq
      (congrArg Scheme.Hom.ker h.symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
