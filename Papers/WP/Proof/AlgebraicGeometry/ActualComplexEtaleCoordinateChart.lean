import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAffineSpaceParameters

/-! Local coordinates based at any complex point of an affine scheme
with an étale map to affine space. At each point of the resulting open,
the section recovers any analytic family with the given central value. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S T : Scheme.{0}}


local notation "ground" => Spec (CommRingCat.of ℂ)
variable {d : ℕ}

structure LocalChart (p : S ⟶ ground) (d : ℕ) where
  projection : S ⟶ Space d
  etale : Etale projection
  base : projection ≫ scalar d = p
  point : Model d → Point S
  domain : Set (Model d)
  isOpen : IsOpen domain
  analytic : ∀ z ∈ domain, AnalyticPoints point z
  section_eq : ∀ z ∈ domain, point z ≫ projection = param z

namespace LocalChart

variable {p : S ⟶ ground} (C : LocalChart p d)

theorem ground_eq {z : Model d} (hz : z ∈ C.domain) : C.point z ≫ p = 𝟙 _ := by
  conv_lhs => rhs; rw [← C.base]
  rw [← Category.assoc, C.section_eq z hz, param_scalar]

theorem injOn : Set.InjOn C.point C.domain := by
  intro z hz y hy h
  have e := congrArg coord ((C.section_eq z hz).symm.trans
    ((congrArg (fun t => t ≫ C.projection) h).trans (C.section_eq y hy)))
  rwa [coord_param, coord_param] at e

def toChart [IsAffine S] [LocallyOfFiniteType p] : ComplexPointChart p C.domain :=
  chart p C.point C.isOpen C.analytic fun _ hz => C.ground_eq hz

def read (v : Point S) : Model d := coord (v ≫ C.projection)

theorem read_point {z : Model d} (hz : z ∈ C.domain) : C.read (C.point z) = z := by
  rw [read, C.section_eq z hz, coord_param]

theorem read_analytic {a : E → Point S} {x : E} (ha : AnalyticPoints a x) :
    AnalyticAt ℂ (fun z => C.read (a z)) x :=
  coord_analytic (ha.comp C.projection)

theorem exists_at [IsAffine S] {π : S ⟶ Space d} [Etale π] (hπ : π ≫ scalar d = p)
    {s : Point S} (hs : s ≫ p = 𝟙 _) :
    ∃ C : LocalChart p d, C.projection = π ∧ C.read s ∈ C.domain ∧ C.point (C.read s) = s := by
  let x := coord (s ≫ π)
  have h : s ≫ π = param x := (param_coord (w := s ≫ π) (by
    rw [Category.assoc, hπ, hs])).symm
  obtain ⟨a, ha⟩ := affine_lift π (param_analytic x) h
  have hy : ∀ᶠ y in 𝓝 x, AnalyticPoints a y :=
    eventually_eventually_nhds.mpr ha.analytic
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hy.and ha.projects)
  exact ⟨⟨π, inferInstance, hπ, a, U, ho, fun _ hz => (hu hz).1, fun _ hz => (hu hz).2⟩,
    rfl, hx, ha.at_center⟩

theorem recovers [IsAffine S] {a : E → Point S} {x : E} (ha : AnalyticPoints a x)
    (hg : ∀ᶠ z in 𝓝 x, a z ≫ p = 𝟙 _) {y : Model d} (hy : y ∈ C.domain)
    (he : a x = C.point y) :
    ∀ᶠ z in 𝓝 x, C.read (a z) ∈ C.domain ∧ a z = C.point (C.read (a z)) := by
  let _ := C.etale
  obtain ⟨b, hb⟩ := affine_lift C.projection (param_analytic y) (C.section_eq y hy)
  have h₁ : ∀ᶠ z in 𝓝 y, C.point z = b z := by
    apply hb.unique (p := id) (c := C.point) tendsto_id
    · intro r
      exact ((show RegularNear _ y from C.analytic y hy).self_of_nhds r).continuousAt
    · filter_upwards [C.isOpen.mem_nhds hy] with z hz
      exact C.section_eq z hz
  have h₂ : Tendsto (fun z => C.read (a z)) (𝓝 x) (𝓝 y) := by
    have h := (C.read_analytic ha).continuousAt.tendsto
    rwa [he, C.read_point hy] at h
  have h₃ : ∀ᶠ z in 𝓝 x, a z = b (C.read (a z)) := by
    apply hb.unique (c := a) h₂
    · intro r
      rw [← he]
      exact ((show RegularNear _ x from ha).self_of_nhds r).continuousAt
    · filter_upwards [hg] with z hz
      exact (param_coord (w := a z ≫ C.projection) (by
        rw [Category.assoc, C.base, hz])).symm
  filter_upwards [h₂.eventually (C.isOpen.eventually_mem hy), h₂.eventually h₁, h₃]
    with z hz h h'
  exact ⟨hz, h'.trans h.symm⟩

end LocalChart

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
