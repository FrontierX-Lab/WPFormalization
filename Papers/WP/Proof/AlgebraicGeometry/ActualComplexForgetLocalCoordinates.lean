import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetComparison

/-! The local forgetful map in analytic coordinates of possibly different dimensions. -/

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

variable {D : Family g n} {P : Pieces Y d} {C : LocalChart D.ground e}

structure Landing (D : Family g n) (C : LocalChart D.ground e) (P : Pieces Y d) where
  chart : ComparisonChart D P
  point : Model e → Point chart.W
  map : Model e → Model d
  analytic : AnalyticOnNhd ℂ map C.domain
  regular : ∀ z ∈ C.domain, AnalyticPoints point z
  left : ∀ z ∈ C.domain, point z ≫ chart.span.left = C.point z
  right : ∀ z ∈ C.domain, point z ≫ chart.span.right =
    (P chart.target).coordinates.point (map z)
  maps : Set.MapsTo map C.domain (P chart.target).coordinates.domain

structure Shrink (U : Set (Model e)) (x : Model e) where
  domain : Set (Model e)
  start : x ∈ domain
  inside : domain ⊆ U
  isOpen : IsOpen domain

def cut {T : Scheme.{0}} {p : T ⟶ k} (L : LocalChart p e) {x : Model e}
    (s : Shrink L.domain x) : LocalChart p e where
  projection := L.projection
  etale := L.etale
  base := L.base
  point := L.point
  domain := s.domain
  isOpen := s.isOpen
  analytic z hz := L.analytic z (s.inside hz)
  section_eq z hz := L.section_eq z (s.inside hz)

theorem land_at (hr : 2 < 2 * g + n) (D : Family g n) [IsAffine D.base] (P : Pieces Y d)
    (hY : chartAtlas Y) (C : LocalChart D.ground e) {x : Model e} (hx : x ∈ C.domain) :
    ∃ s : Shrink C.domain x, Nonempty (Landing D (cut C s) P) := by
  obtain ⟨A,w,y,hy,hl,hr'⟩ := compare_at hr D P hY (C.point x) (C.ground_eq hx)
  let T := (P A.target).coordinates
  let _ := (P A.target).affine
  obtain ⟨b,hb⟩ := affine_lift A.span.left (C.analytic x hx) hl
  have hg : ∀ᶠ z in 𝓝 x, (b z ≫ A.span.right) ≫ (P.family A.target).ground = 𝟙 _ := by
    filter_upwards [hb.projects, C.isOpen.mem_nhds hx] with z hz hz'
    rw [Category.assoc, ← A.span.comm, ← Category.assoc, hz, C.ground_eq hz']
  have ht := hb.analytic.comp A.span.right
  have he : b x ≫ A.span.right = T.point y := by rw [hb.at_center, hr']
  have ha := (T.read_analytic ht).eventually_analyticAt
  have hu : ∀ᶠ z in 𝓝 x, AnalyticPoints b z := eventually_eventually_nhds.mpr hb.analytic
  obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp ((C.isOpen.eventually_mem hx).and
    (ha.and (hu.and (hb.projects.and (T.recovers ht hg hy he)))))
  exact ⟨⟨U,hx',fun _ h => (hU h).1,ho⟩,⟨⟨A,b,fun z => T.read (b z ≫ A.span.right),
    fun _ h => (hU h).2.1, fun _ h => (hU h).2.2.1, fun _ h => (hU h).2.2.2.1,
    fun _ h => (hU h).2.2.2.2.2, fun _ h => (hU h).2.2.2.2.1⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
