import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularFreshIso
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkCritical

/-! Detect the critical locus at a regular point of any fibre. -/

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

variable {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}

theorem regular_critical_iff (B : Lift hr C)
    (hreg : SmoothAt C.prestable.projection (B.point (IsLocalRing.closedPoint ℂ)))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0) :
    critical (drop hr B.A) B.x ↔
      ∃ i, B.x ≫ mark hr B.A = B.x ≫ (drop hr B.A).old.prestable.marks i := by
  constructor
  · intro hx
    by_contra hn
    have h (i : Fin n) : B.point ≠ C.prestable.marks i :=
      fun hi => hn ⟨i, (B.point_eq_iff i).mp hi⟩
    let _ : IsIso ((Pbk B.x).map (conormalMap (mark hr B.A) (B.A.family.prestable.marks 0)
        (drop hr B.A).c (𝟙 _) (Category.id_comp _).symm)) := regular_fresh_iso B hreg h
    let a := (Pbk B.x).map (change hr s) ≫ (unitPullbackIso B.x).hom
    have hi : IsIso a := by
      rw [show a = _ ≫ _ from rfl, change, Functor.map_comp, Functor.map_comp]
      infer_instance
    have ha : a = 0 := by
      unfold a
      rw [(change_zero hr s B.x).mpr hx, zero_comp]
    have he : 𝟙 (unit k) = 0 := by
      calc
        _ = inv a ≫ a := (IsIso.inv_hom_id a).symm
        _ = _ := by rw [show inv a ≫ a = inv a ≫ 0 from congrArg (inv a ≫ ·) ha, comp_zero]
    have h' := congrArg (fun f : unit k ⟶ unit k => unitCoefficient f) he
    change (1 : Γ(k, ⊤)) = 0 at h'
    have hu := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom h'
    rw [map_one, map_zero] at hu
    exact one_ne_zero hu
  rintro ⟨i, hi⟩
  exact fresh_zero B i ((B.point_eq_iff i).mpr hi)

end LocalRead

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
