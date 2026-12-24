import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPlot

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

structure Panels (X : Scheme.{0}) where
  Index : Type
  finite : Finite Index
  dom : Index → Scheme.{0}
  affine : ∀ i, IsAffine (dom i)
  incl : ∀ i, dom i ⟶ X
  opens : ∀ i, IsOpenImmersion (incl i)
  covers : ∀ t : Point X, ∃ i, ∃ y : Point (dom i), y ≫ incl i = t

namespace Panels

attribute [instance] affine opens finite

theorem exists_panels [CompactSpace X] : Nonempty (Panels X) := by
  let A := X.affineCover.finiteSubcover
  refine ⟨⟨A.I₀,inferInstance,A.X,fun i => ?_,A.f,fun i => inferInstance,?_⟩⟩
  · dsimp [A]
    infer_instance
  intro t
  obtain ⟨i,y,hy⟩ := A.exists_eq (t (IsLocalRing.closedPoint ℂ))
  have hs : Set.range t ⊆ Set.range (A.f i) := by
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
    exact ⟨y,hy⟩
  exact ⟨i,IsOpenImmersion.lift (A.f i) t hs,IsOpenImmersion.lift_fac _ _ _⟩

variable (A : Panels X) (p : X ⟶ k₀) [LocallyOfFiniteType p]

def region (i : A.Index) (B : ℝ) : Set (Point X) :=
  {t | ∃ y : Point (A.dom i), y ≫ A.incl i = t ∧ bounded (A.incl i ≫ p) B y}

theorem region_open (i : A.Index) {B : ℝ} {b : ℂ → Point X} {z : ℂ}
    (h : Plot b z) (hb : b z ∈ A.region p i B) :
    ∀ᶠ w in 𝓝 z, b w ∈ A.region p i B := by
  obtain ⟨t,ht,ht'⟩ := hb
  obtain ⟨c,hc,hc'⟩ := h.lift _ ht
  have he : c z = t := (cancel_mono (A.incl i)).mp (hc'.self_of_nhds.trans ht.symm)
  have hl : PointLimit c (𝓝 z) (c z) :=
    fun r => ((show RegularNear _ z from hc).self_of_nhds r).continuousAt
  rw [he] at hl
  filter_upwards [hc',bounds_open _ hl ht'] with w hw hw'
  exact ⟨c w,hw,hw'⟩

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
