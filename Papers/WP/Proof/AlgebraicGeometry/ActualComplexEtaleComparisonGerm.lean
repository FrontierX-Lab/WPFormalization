import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEtaleCoordinateChart

/-! A comparison through an étale span between two charts determines
a local holomorphic arrow. Reversing the span gives the inverse germ. -/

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

structure ArrowGerm (C : LocalChart p d) (D : LocalChart q d) (f : W ⟶ S) (g : W ⟶ T)
    (w : Point W) (x y : Model d) where
  point : Model d → Point W
  lift : PointLift f C.point x w point
  arrow : Model d → Model d
  center : arrow x = y
  analytic : AnalyticAt ℂ arrow x
  side : ∀ᶠ z in 𝓝 x, z ∈ C.domain ∧ arrow z ∈ D.domain ∧
    point z ≫ g = D.point (arrow z)

namespace ArrowGerm

variable {C : LocalChart p d} {D : LocalChart q d}

theorem exists_at [IsAffine W] [IsAffine S] [IsAffine T] [Etale f]
    (he : f ≫ p = g ≫ q) (hx : x ∈ C.domain) (hy : y ∈ D.domain)
    (hl : w ≫ f = C.point x) (hr : w ≫ g = D.point y) :
    Nonempty (ArrowGerm C D f g w x y) := by
  obtain ⟨b, hb⟩ := affine_lift f (C.analytic x hx) hl
  have hg : ∀ᶠ z in 𝓝 x, (b z ≫ g) ≫ q = 𝟙 _ := by
    filter_upwards [hb.projects, C.isOpen.mem_nhds hx] with z hz hz'
    rw [Category.assoc, ← he, ← Category.assoc, hz, C.ground_eq hz']
  have ht := hb.analytic.comp g
  have he' : b x ≫ g = D.point y := by rw [hb.at_center, hr]
  refine ⟨⟨b, hb, fun z => D.read (b z ≫ g), ?_, D.read_analytic ht, ?_⟩⟩
  · rw [he', D.read_point hy]
  · exact (C.isOpen.eventually_mem hx).and (D.recovers ht hg hy he')

variable (A : ArrowGerm C D f g w x y) (B : ArrowGerm D C g f w y x)

theorem tends : Tendsto A.arrow (𝓝 x) (𝓝 y) := by
  have h := A.analytic.continuousAt.tendsto
  rwa [A.center] at h

theorem inverse_points : ∀ᶠ z in 𝓝 x, A.point z = B.point (A.arrow z) := by
  apply B.lift.unique (c := A.point) A.tends
  · intro r
    conv => rhs; rw [← A.lift.at_center]
    exact ((show RegularNear _ x from A.lift.analytic).self_of_nhds r).continuousAt
  · exact A.side.mono fun _ hz => hz.2.2

theorem inverse : ∀ᶠ z in 𝓝 x, B.arrow (A.arrow z) = z := by
  filter_upwards [A.inverse_points B, A.tends.eventually B.side, A.lift.projects, A.side]
    with z he hB hA hz
  apply C.injOn hB.2.1 hz.1
  rw [← hB.2.2, ← he, hA]

theorem unique (A' : ArrowGerm C D f g w x y) :
    ∀ᶠ z in 𝓝 x, A.point z = A'.point z ∧ A.arrow z = A'.arrow z := by
  have he : ∀ᶠ z in 𝓝 x, A.point z = A'.point z := by
    apply A'.lift.unique (p := id) (c := A.point) tendsto_id _ A.lift.projects
    intro r
    conv => rhs; rw [← A.lift.at_center]
    exact ((show RegularNear _ x from A.lift.analytic).self_of_nhds r).continuousAt
  filter_upwards [he, A.side, A'.side] with z hz ha ha'
  refine ⟨hz, D.injOn ha.2.1 ha'.2.1 ?_⟩
  rw [← ha.2.2, ← ha'.2.2, hz]

end ArrowGerm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
