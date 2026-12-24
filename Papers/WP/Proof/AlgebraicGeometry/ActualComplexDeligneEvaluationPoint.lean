import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalChoice
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneEvaluationPoint

/-! Closed geometric representatives of all evaluations in a good cut.
Kernel containment on positive homogeneous pieces suffices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

structure Place (D : Cut F d u) (i : Fin u) where
  point : ground ⟶ X
  section_eq : point ≫ q = 𝟙 _
  detects : ∀ (e : ℕ) (_ : 0 < e) (s : Split.Sections F e),
    point p₀ ∈ actualZariskiLinePowerSections_nonvanishing O U s → D.eval i (E e s) ≠ 0

theorem place (hr : 2 < 2 * g + n) (h : Good D) (i : Fin u) : Nonempty (Place D i) := by
  let _ : IsProper q := F.prestable.proper
  let _ : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨x,hx⟩ := Split.actual_evaluation hr h i
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set X)) ⟨x,subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  refine ⟨⟨pointOfClosedPoint q y hc,pointOfClosedPoint_comp q y hc,?_⟩⟩
  intro e he s hs
  rw [pointOfClosedPoint_apply] at hs
  have hv : x ⤳ y := specializes_iff_mem_closure.mpr hy
  exact (hx e he s).mp (hv.mem_open (Opens.isOpen _) hs)

variable {i : Fin u} (A : Place D i)

theorem Place.has_frame : ∃ j, ⊤ ≤ A.point ⁻¹ᵁ dom j := by
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp ((frame).covers.symm ▸ Opens.mem_top (A.point p₀))
  refine ⟨j,fun z _ => ?_⟩
  change A.point z ∈ dom j
  rw [Subsingleton.elim z p₀]
  exact ⟨trivial,hj⟩

variable {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

def Place.read (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) : ringOf F →ₐ[ℂ] ℂ :=
  Split.eval q O U A.point h A.section_eq

theorem Place.nonzero (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (he : 0 < e) {a : ringOf F}
    (ha : a ∈ actualStablePowerPiece F e)
    (hn : A.read h a ≠ 0) : D.eval i a ≠ 0 := by
  obtain ⟨s,rfl⟩ := ha
  apply A.detects e he s
  change A.read h (E e s) ≠ 0 at hn
  rw [Place.read,Split.eval_of,actualLinePowerRationalFrameEvaluation_ne_zero_iff _ _ _ _
    (Split.unit F)] at hn
  exact hn

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
