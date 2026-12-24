import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkTested
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphFunction
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointTransport

/-! On a smooth old fibre the critical set is exactly the original markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

namespace LocalRead


variable {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]

theorem critical_iff (B : Lift hr C)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0) :
    critical (drop hr B.A) B.x ↔
      ∃ i, B.x ≫ mark hr B.A = B.x ≫ (drop hr B.A).old.prestable.marks i := by
  constructor
  · intro hx
    by_contra hn
    have h (i : Fin n) : B.point ≠ C.prestable.marks i :=
      fun hi => hn ⟨i,(B.point_eq_iff i).mp hi⟩
    let r := B.point (IsLocalRing.closedPoint ℂ)
    have hr' : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen := by
      intro y _
      rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
      exact ((atlas C) r).originalOpen_mem
    apply Vertical.nonzero B s r hr' h
    let _ := separated C
    have ha : (Pbk B.x).map (change hr s) = 0 := (change_zero hr s B.x).mpr hx
    have hb : derivative B s = 0 := by
      rw [derivative,Omega.value,ha,zero_comp,comp_zero]
    unfold number
    rw [(Omega.read_zero (atlas C) r B.point hr' (derivative B s)).mpr hb]
    exact map_zero (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
  rintro ⟨i,hi⟩
  exact fresh_zero B i ((B.point_eq_iff i).mpr hi)

end LocalRead

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
