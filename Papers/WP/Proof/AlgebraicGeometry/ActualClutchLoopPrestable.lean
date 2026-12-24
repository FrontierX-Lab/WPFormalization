import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopMarked

/-! The pinched projection and the untouched marks form a pointed prestable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
open SepTree.Cutting
namespace Pinch

variable (C : StableMarkedCurveFamily (pt K) g (n + 2))
local notation "σ" => C.prestable.marks
local notation "q" => C.prestable.projection
variable (P : Pinch C.prestable.projection (C.prestable.marks 0) (C.prestable.marks 1))
variable {L : Type} [Field L]

theorem survives (i : Fin n) : survivors (σ) i o ∈ P.V := by
  have hx (j : Fin (n + 2)) (hj : i.succ.succ ≠ j) :
      survivors (σ) i o ≠ (σ) j o := fun h =>
    Set.disjoint_left.mp (C.prestable.disjoint hj) (Set.mem_range_self o) ⟨o,h.symm⟩
  exact (P.complement _).mpr ⟨hx 0 i.succ.succ_ne_zero,
    hx 1 (fun he => i.succ_ne_zero (Fin.succ_injective _ he))⟩

abbrev marks := P.retained (survivors (σ))

theorem pairwise : Pairwise fun i j => Disjoint (Set.range (marks C P i))
    (Set.range (marks C P j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  rw [Subsingleton.elim x o,Subsingleton.elim y o] at he
  have hr := P.off_injective (survives C P j) (survives C P i) he
  exact Set.disjoint_left.mp (C.prestable.disjoint
    (show i.succ.succ ≠ j.succ.succ from fun he =>
      hij (Fin.succ_injective _ (Fin.succ_injective _ he)))) (Set.mem_range_self o) ⟨o,hr⟩

def pointed : PointedPrestableFamily (pt K) (g + 1) n := by
  let _ := C.prestable.proper
  let _ := P.proper
  exact {
    curve := P.Y
    projection := P.d
    proper := P.proper
    flat := inferInstance
    lfp := inferInstance
    connected := geom_connected C P
    reduced := geometricallyReduced_of_actualNodalFieldFibres P.d (field_nodal C P)
    geometricFibres := fun _ _ y => (all_fibres C P y).some
    marks := marks C P
    section_eq := fun i => by
      change ((σ) i.succ.succ ≫ P.m) ≫ P.d = _
      rw [Category.assoc,P.over_base,C.prestable.section_eq]
    disjoint := pairwise C P
    smoothMarks := fun i => P.smooth_section _ (survives C P i)
      (C.prestable.smoothMarks i.succ.succ) }

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
