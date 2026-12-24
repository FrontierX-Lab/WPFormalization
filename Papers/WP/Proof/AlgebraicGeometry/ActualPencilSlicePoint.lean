import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceVersal

/-! Étale slices at complex points of versal families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

abbrev Model (g n : ℕ) := StableMarkedFamilyOver K g n

def pointed (p : S ⟶ K) (F : StableMarkedCurveFamily S g n) [LocallyOfFiniteType p] :
    Model g n where
  base := S
  ground := p
  family := F
  noetherian := LocallyOfFiniteType.isLocallyNoetherian p

/-- A slice through a given point retains all comparisons over that point. -/
theorem Versal.slice (h : Versal p F) [LocallyOfFiniteType p] (hr : 2 < 2 * g + n)
    (w : K ⟶ S) (hw : w ≫ p = 𝟙 _) :
    ∃ Y : Model g n, LocallyOfFiniteType Y.ground ∧ Normalized Y.ground Y.family ∧
      ∀ (D : StableMarkedCurveFamily K g n) (L : MarkedChartSpan (𝟙 K) p D F K),
        L.right = w → Nonempty (MarkedChartSpan (𝟙 K) Y.ground D Y.family K) := by
  obtain ⟨R, j, hj, z, hz⟩ := Scheme.exists_Spec_apply_eq (w (IsLocalRing.closedPoint ℂ))
  have hrange : Set.range w ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact ⟨z, hz⟩
  let y := IsOpenImmersion.lift j w hrange
  have hy : y ≫ j = w := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨Z, k, hk, hm, ⟨t, ht⟩, hN⟩ := Versal.slice_affine (h.restrict hr j) hr y
    (by rw [← Category.assoc, hy, hw])
  refine ⟨pointed (k ≫ j ≫ p) (cartesianStableFamily (cartesianStableFamily F j) k),
    inferInstanceAs (LocallyOfFiniteType (k ≫ j ≫ p)), hN, ?_⟩
  intro D L he
  let B := L.liftRight j y (hy.trans he.symm)
  exact ⟨B.liftRight k t ht⟩

theorem complex_point {ι : Type} {Y : ι → Model g n}
    [∀ i, LocallyOfFiniteType (Y i).ground] (hr : 2 < 2 * g + n)
    (hc : CoversComplexCurves Y) (D : StableMarkedCurveFamily K g n) :
    ∃ (i : ι) (L : MarkedChartSpan (𝟙 K) (Y i).ground D (Y i).family K),
      L.right ≫ (Y i).ground = 𝟙 K := by
  obtain ⟨i, P, ⟨L⟩, ⟨w⟩⟩ := hc D
  obtain ⟨Q, ⟨e⟩, _, ht, _⟩ := exists_actualStableChartPullback (𝟙 K) (Y i).ground D
    (Y i).family hr
  let C := MarkedChartSpan.represented e
  obtain ⟨f, _, _⟩ := MarkedChartSpan.represented_universal e L
  let : LocallyOfFiniteType C.left := inferInstanceAs
    (LocallyOfFiniteType (Q.hom ≫ pullback.fst (𝟙 K) (Y i).ground))
  let : JacobsonSpace ↥Q.left := LocallyOfFiniteType.jacobsonSpace C.left
  obtain ⟨x, _, hxc⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set Q.left).Nonempty from ⟨f w, trivial⟩) isClosed_univ.isLocallyClosed
  let y := pointOfClosedPoint C.left x hxc
  have hy : y ≫ C.left = 𝟙 _ := pointOfClosedPoint_comp C.left x hxc
  let B := C.reindex y
  refine ⟨i, B, ?_⟩
  rw [← B.comm, Category.comp_id]
  exact hy

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
