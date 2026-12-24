import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeParameters

/-! Lift a comparison of the original families to an arrow between the corresponding patches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Realization

open StableReal ComplexEtale

local notation "st" => Newton.stable

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}
variable (a b : Patch u) {W : Scheme.{0}}

abbrev Span (W : Scheme.{0}) :=
  MarkedChartSpan (families st a.i).ground (families st b.i).ground
    (families st a.i).family (families st b.i).family W

variable (C : Span a b W)

local notation "j" => Neighbourhood.inc (Chart.patch a.i a.x)
local notation "k" => Neighbourhood.inc (Chart.patch b.i b.x)

abbrev restricted := pullback (pullback.fst C.left j ≫ C.right) k
abbrev first := pullback.fst (pullback.fst C.left j ≫ C.right) k
abbrev forget : restricted a b C ⟶ W := first a b C ≫ pullback.fst C.left j
def comparison := (C.flip.restrictRight j).flip.restrictRight k

theorem affine [IsAffine W] : IsAffine (restricted a b C) := by
  unfold restricted
  infer_instance

theorem immersion : IsOpenImmersion (forget a b C) := by
  unfold forget first
  infer_instance

theorem left : (comparison a b C).left ≫ j = forget a b C ≫ C.left := by
  change (first a b C ≫ pullback.snd C.left j) ≫ j = _
  rw [Category.assoc,← pullback.condition,← Category.assoc]

theorem right : (comparison a b C).right ≫ k = forget a b C ≫ C.right := by
  change pullback.snd (pullback.fst C.left j ≫ C.right) k ≫ k = _
  rw [← pullback.condition,← Category.assoc]

def transport : restricted a b C ⟶ Chart.scheme a.x b.x :=
  ((Chart.original a.i b.i a.x b.x).universal (comparison a b C)).choose

theorem factors :
    (comparison a b C).Factors (Chart.original a.i b.i a.x b.x).span (transport a b C) :=
  ((Chart.original a.i b.i a.x b.x).universal (comparison a b C)).choose_spec.1

theorem through [IsAffine W] [CompleteSpace V] {w : V → Point W} (hw : AnalyticPoints w u)
    (hl : ∀ᶠ t in 𝓝 u, w t ≫ C.left = a.param t ≫ j)
    (hr : ∀ᶠ t in 𝓝 u, w t ≫ C.right = b.param t ≫ k) :
    ∃ (g : Arrow a b) (e : V → Point (restricted a b C)),
      AnalyticPoints e u ∧ ∀ᶠ t in 𝓝 u,
        e t ≫ forget a b C = w t ∧ e t ≫ transport a b C = g.branch t := by
  let _ := affine a b C
  let _ := immersion a b C
  let v := pullback.lift (w u) (a.param u) hl.self_of_nhds
  have hv : v ≫ pullback.fst C.left j = w u := pullback.lift_fst _ _ _
  have h : v ≫ pullback.fst C.left j ≫ C.right = b.param u ≫ k := by
    rw [← Category.assoc,hv]
    exact hr.self_of_nhds
  let y := pullback.lift v (b.param u) h
  have hy : y ≫ forget a b C = w u := by
    rw [forget,first,pullback.lift_fst_assoc]
    exact hv
  obtain ⟨e,he⟩ := affine_lift _ hw hy
  let f := transport a b C
  have hf : ∀ᶠ t in 𝓝 u, (e t ≫ f) ≫ Chart.source a.x b.x = a.param t ∧
      (e t ≫ f) ≫ Chart.target a.x b.x = b.param t := by
    have h₁ : f ≫ Chart.source a.x b.x = (comparison a b C).left := (factors a b C).1
    have h₂ : f ≫ Chart.target a.x b.x = (comparison a b C).right := (factors a b C).2.1
    filter_upwards [he.projects,hl,hr] with t ht ht₁ ht₂
    constructor
    · apply (cancel_mono j).mp
      rw [Category.assoc (e t),h₁,Category.assoc,left,← Category.assoc,ht,ht₁]
    · apply (cancel_mono k).mp
      rw [Category.assoc (e t),h₂,Category.assoc,right,← Category.assoc,ht,ht₂]
  obtain ⟨d,hd,_⟩ := Chart.lift a.x b.x a.regular hf.self_of_nhds.1
  have hd' : ∀ᶠ t in 𝓝 u, e t ≫ f = d t := by
    refine hd.unique (p := id) (c := fun t => e t ≫ f) tendsto_id ?_
      (hf.mono fun _ h' => h'.1)
    intro r
    exact ((show RegularNear _ u from he.analytic.comp f).self_of_nhds r).continuousAt
  have ht : ∀ᶠ t in 𝓝 u, d t ≫ Chart.target a.x b.x = b.param t := by
    filter_upwards [hd',hf] with t hp hq
    rw [← hp]
    exact hq.2
  refine ⟨⟨d,?_,ht⟩,e,he.analytic,he.projects.and hd'⟩
  rw [hd.at_center]
  exact hd

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Realization
