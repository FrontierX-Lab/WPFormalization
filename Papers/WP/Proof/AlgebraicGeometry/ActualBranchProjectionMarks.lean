import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionSingular

/-! Shrink the window to exclude all marked sections missing the centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R A : Type} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    {g n : ℕ}

local notation "k" => ResidueField R
local notation "ι" => Spec.map (CommRingCat.ofHom (residue R))
local notation "V" => Spec (CommRingCat.of R)

theorem section_at_centre {T : Scheme.{0}} {p : T ⟶ V} {x : T} (hx : p x = closedPoint R)
    (a : V ⟶ T) (ha : a ≫ p = 𝟙 _) (h : x ∈ Set.range a) : a (closedPoint R) = x := by
  obtain ⟨u, rfl⟩ := h
  rw [← Scheme.Hom.comp_apply, ha] at hx
  exact congrArg a (show u = closedPoint R from hx).symm

theorem Window.node_no_mark (E : StableMarkedCurveFamily (V) g n)
    {x : E.prestable.curve} (h : E.prestable.projection x = closedPoint R)
    {d : R} (W : Window E.prestable.projection x (NodeRing R d))
    (hx : nodeX d ∈ W.centre.asIdeal) (hy : nodeY d ∈ W.centre.asIdeal)
    (i : Fin n) : x ∉ Set.range (E.prestable.marks i) := by
  intro hi
  let F := E.prestable
  let z := fibreMarks F (ι) i (closedPoint (k))
  have hz : pullback.fst F.projection (ι) z = x := by
    change (fibreMarks F (ι) i ≫ pullback.fst _ _) (closedPoint (k)) = _
    rw [show fibreMarks F (ι) i ≫ pullback.fst F.projection (ι) = (ι) ≫ F.marks i from
      pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]
    rw [show (ι) (closedPoint (k)) = closedPoint R from comap_closedPoint (residue R)]
    exact section_at_centre h _ (F.section_eq i) hi
  exact W.node_singular hx hy h z hz
    (actualStableMark_smoothAt_overField (cartesianStableFamily E (ι)) i (closedPoint (k)))

omit [IsLocalRing R] in
theorem Window.avoid_other (F : PointedPrestableFamily (V) g n) {x : F.curve}
    (W : Window F.projection x A) :
    ∃ U : Window F.projection x A, U.centre = W.centre ∧
      ∀ i, x ∉ Set.range (F.marks i) → Disjoint (Set.range U.inc) (Set.range (F.marks i)) := by
  classical
  let I := {i : Fin n // x ∉ Set.range (F.marks i)}
  let Z := ⋃ i : I, Set.range (F.marks i.val)
  have hZ : IsClosed Z := by
    apply isClosed_iUnion_of_finite
    intro i
    have : IsProper F.projection := F.proper
    have : IsClosedImmersion (F.marks i.val ≫ F.projection) := by
      rw [F.section_eq]; infer_instance
    have := IsClosedImmersion.of_comp (F.marks i.val) F.projection
    exact (F.marks i.val).isClosedEmbedding.isClosed_range
  let U : F.curve.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hx : x ∈ U := fun hx => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact i.property hi
  obtain ⟨Y, hy, hi⟩ := W.refine_open U hx
  refine ⟨Y, hy, fun i h => Set.disjoint_left.mpr ?_⟩
  intro z hz h'
  exact hi hz (Set.mem_iUnion.mpr ⟨⟨i, h⟩, h'⟩)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
