import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyComponent

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ

theorem lift_at (i : Y ⟶ X) [IsOpenImmersion i] (p : Point X)
    (hp : p (o) ∈ Set.range i) : ∃ b : Point Y, b ≫ i = p := by
  have hs : Set.range p ⊆ Set.range i := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (o)]
    exact hp
  exact ⟨_,IsOpenImmersion.lift_fac i p hs⟩

theorem Plot.continuous (h : ∀ z, Plot a z) :
    Continuous (fun z => a z (o)) := by
  apply continuous_def.mpr
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let U : X.Opens := ⟨V,hV⟩
  obtain ⟨w,hw⟩ := lift_at U.ι (a z) ((U.range_ι).symm ▸
    (show a z (o) ∈ (U : Set X) from hz))
  obtain ⟨b,_,hb⟩ := (h z).lift _ hw
  filter_upwards [hb] with t ht
  change a t (o) ∈ V
  rw [← ht]
  exact (b t (o)).property

theorem Plot.lift_along (i : Y ⟶ X) [IsOpenImmersion i] (h : ∀ z, Plot a z)
    (hp : ∀ z, a z (o) ∈ Set.range i) :
    ∃ b : ℂ → Point Y, (∀ z, Plot b z) ∧ ∀ z, b z ≫ i = a z := by
  choose b hb using fun z => lift_at i (a z) (hp z)
  refine ⟨b,fun z => ?_,hb⟩
  obtain ⟨T,hT,r,c,hc,he⟩ := h z
  let t := pullback.lift (c z) (b z) (he.self_of_nhds.trans (hb z).symm)
  obtain ⟨R,hR,j,hj,u,hu⟩ := through t
  have h₀ : u ≫ j ≫ pullback.fst r i = c z := by
    rw [← Category.assoc,hu]; simp [t]
  obtain ⟨d,hd⟩ := affine_lift (j ≫ pullback.fst r i) hc h₀
  refine ⟨R,hR,j ≫ pullback.snd r i,d,hd.analytic,?_⟩
  filter_upwards [hd.projects,he] with w hw hw'
  apply (cancel_mono i).mp
  rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc j,
    ← Category.assoc,hw,hw',hb]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
