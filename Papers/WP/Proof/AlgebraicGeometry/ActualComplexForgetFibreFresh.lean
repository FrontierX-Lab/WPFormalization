import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreLift
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchNoncollisionOpen

/-! Add a disjoint smooth point in position zero without changing the underlying curve. -/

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

structure Fresh {S : Scheme.{0}} (F : StableMarkedCurveFamily S g n) where
  a : S ⟶ F.prestable.curve
  sec : a ≫ F.prestable.projection = 𝟙 _
  smooth : SmoothSectionNeighbourhood F.prestable.projection a
  apart : ∀ i, Disjoint (Set.range a) (Set.range (F.prestable.marks i))

namespace Fresh

variable {S : Scheme.{0}} {F : StableMarkedCurveFamily S g n} (P : Fresh F)

def data : PointedPrestableFamily S g (n + 1) where
  curve := F.prestable.curve
  projection := F.prestable.projection
  marks := Fin.cases P.a F.prestable.marks
  proper := F.prestable.proper
  flat := F.prestable.flat
  lfp := F.prestable.lfp
  connected := F.prestable.connected
  reduced := F.prestable.reduced
  geometricFibres := F.prestable.geometricFibres
  section_eq := Fin.cases P.sec F.prestable.section_eq
  disjoint := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact P.apart _
    · exact (P.apart _).symm
    exact F.prestable.disjoint (fun h => hij (congrArg Fin.succ h))
  smoothMarks := Fin.cases P.smooth F.prestable.smoothMarks

def family : StableMarkedCurveFamily S g (n + 1) where
  prestable := P.data
  stable := by
    intro K _ _ y
    let q := pullback.snd F.prestable.projection y
    let s := fibreMarks P.data y
    let t := fibreMarks F.prestable y
    let r : MarkedFamilyIso q q s s → MarkedFamilyIso q q t t := fun u =>
      ⟨u.iso,u.hom_over, fun i => u.marks i.succ⟩
    let _ : Finite (MarkedFamilyIso q q t t) := F.stable K y
    exact Finite.of_injective r (fun _ _ h => MarkedFamilyIso.ext_iso
      (congrArg (fun v : MarkedFamilyIso q q t t => v.iso) h))

theorem keep : SelectedChart.StaysStable Submersion.keep P.family :=
  fun K _ _ y => F.stable K y

def ofPoint (F : StableMarkedCurveFamily k g n) [Smooth F.prestable.projection]
    (p : k ⟶ F.prestable.curve) (hp : p ≫ F.prestable.projection = 𝟙 _)
    (h : ∀ i, p ≠ F.prestable.marks i) : Fresh F where
  a := p
  sec := hp
  smooth := {
    U := F.prestable.curve
    j := 𝟙 _
    sectionLift := p
    factor := Category.comp_id _ }
  apart := by
    let _ := F.prestable.proper
    intro i
    rw [Set.disjoint_left]
    rintro _ hw ⟨z,rfl⟩
    exact avoid_mark F.prestable.projection p _ hp
      (F.prestable.section_eq i) (𝟙 k) (by simpa using h i) z hw

end Fresh

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
