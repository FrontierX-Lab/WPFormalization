import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEtaleComparisonGerm

/-! Biholomorphic coordinate changes through actual comparison points.
The two projections agree throughout the domain of the partial homeomorphism. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {S T : Scheme.{0}}


local notation "ground" => Spec (CommRingCat.of ℂ)
variable {d : ℕ}

variable {W : Scheme.{0}} {p : S ⟶ ground} {q : T ⟶ ground}
    {f : W ⟶ S} {g : W ⟶ T} {x y : Model d} {w : Point W}

structure Comparison (C : LocalChart p d) (D : LocalChart q d) (f : W ⟶ S) (g : W ⟶ T)
    (w : Point W) (x y : Model d) where
  change : OpenPartialHomeomorph (Model d) (Model d)
  point : Model d → Point W
  center : x ∈ change.source
  at_center : point x = w
  maps_center : change x = y
  source : change.source ⊆ C.domain
  target : change.target ⊆ D.domain
  analytic : AnalyticOnNhd ℂ change change.source
  analytic_inv : AnalyticOnNhd ℂ change.symm change.target
  regular : ∀ z ∈ change.source, AnalyticPoints point z
  left : ∀ z ∈ change.source, point z ≫ f = C.point z
  right : ∀ z ∈ change.source, point z ≫ g = D.point (change z)

namespace Comparison

variable {C : LocalChart p d} {D : LocalChart q d}

private theorem good (A : ArrowGerm C D f g w x y) (B : ArrowGerm D C g f w y x) :
    ∃ U : Set (Model d), IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, z ∈ C.domain ∧
      B.arrow (A.arrow z) = z ∧ AnalyticAt ℂ A.arrow z ∧ AnalyticPoints A.point z ∧
      A.point z ≫ f = C.point z ∧ A.point z ≫ g = D.point (A.arrow z) := by
  have h : ∀ᶠ z in 𝓝 x, AnalyticPoints A.point z :=
    eventually_eventually_nhds.mpr A.lift.analytic
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (A.side.and ((A.inverse B).and
    (A.analytic.eventually_analyticAt.and (h.and A.lift.projects))))
  exact ⟨U, ho, hx, fun _ hz => ⟨(hu hz).1.1, (hu hz).2.1, (hu hz).2.2.1,
    (hu hz).2.2.2.1, (hu hz).2.2.2.2, (hu hz).1.2.2⟩⟩

theorem exists_at [IsAffine W] [IsAffine S] [IsAffine T] [Etale f] [Etale g]
    (he : f ≫ p = g ≫ q) (hx : x ∈ C.domain) (hy : y ∈ D.domain)
    (hl : w ≫ f = C.point x) (hr : w ≫ g = D.point y) :
    Nonempty (Comparison C D f g w x y) := by
  obtain ⟨A⟩ := ArrowGerm.exists_at he hx hy hl hr
  obtain ⟨B⟩ := ArrowGerm.exists_at he.symm hy hx hr hl
  obtain ⟨U, hu, hxu, hA⟩ := good A B
  obtain ⟨V, hv, hyv, hB⟩ := good B A
  let e : OpenPartialHomeomorph (Model d) (Model d) :=
    { toFun := A.arrow
      invFun := B.arrow
      source := U ∩ A.arrow ⁻¹' V
      target := V ∩ B.arrow ⁻¹' U
      map_source' := fun z hz => ⟨hz.2, by
        change B.arrow (A.arrow z) ∈ U
        rw [(hA z hz.1).2.1]
        exact hz.1⟩
      map_target' := fun z hz => ⟨hz.2, by
        change A.arrow (B.arrow z) ∈ V
        rw [(hB z hz.1).2.1]
        exact hz.1⟩
      left_inv' := fun z hz => (hA z hz.1).2.1
      right_inv' := fun z hz => (hB z hz.1).2.1
      open_source := isOpen_iff_mem_nhds.mpr fun z hz =>
        inter_mem (hu.mem_nhds hz.1) ((hA z hz.1).2.2.1.continuousAt
          (hv.mem_nhds hz.2))
      open_target := isOpen_iff_mem_nhds.mpr fun z hz =>
        inter_mem (hv.mem_nhds hz.1) ((hB z hz.1).2.2.1.continuousAt
          (hu.mem_nhds hz.2))
      continuousOn_toFun := fun z hz => (hA z hz.1).2.2.1.continuousAt.continuousWithinAt
      continuousOn_invFun := fun z hz => (hB z hz.1).2.2.1.continuousAt.continuousWithinAt }
  exact ⟨⟨e, A.point, ⟨hxu, show A.arrow x ∈ V by rwa [A.center]⟩,
    A.lift.at_center, A.center, fun {z} hz => (hA z hz.1).1, fun {z} hz => (hB z hz.1).1,
    fun z hz => (hA z hz.1).2.2.1, fun z hz => (hB z hz.1).2.2.1,
    fun z hz => (hA z hz.1).2.2.2.1, fun z hz => (hA z hz.1).2.2.2.2.1,
    fun z hz => (hA z hz.1).2.2.2.2.2⟩⟩

variable (A : Comparison C D f g w x y)

theorem smooth : ContDiffOn ℝ ∞ A.change A.change.source :=
  fun z hz => ((A.analytic z hz).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

def toChart [IsAffine W] [LocallyOfFiniteType (f ≫ p)] :
    ComplexPointChart (f ≫ p) A.change.source :=
  chart (f ≫ p) A.point A.change.open_source A.regular fun z hz => by
    rw [← Category.assoc, A.left z hz, C.ground_eq (A.source hz)]

end Comparison

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
