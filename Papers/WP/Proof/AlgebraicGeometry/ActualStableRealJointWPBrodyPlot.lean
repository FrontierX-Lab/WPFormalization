import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyAffine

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

variable {Z : Scheme.{0}} {a : ℂ → Point X} {z : ℂ}

def Plot (g : ℂ → Point X) (x : ℂ) : Prop :=
  ∃ (T : Scheme.{0}) (_ : IsAffine T) (j : T ⟶ X) (b : ℂ → Point T),
    AnalyticPoints b x ∧ ∀ᶠ w in 𝓝 x, b w ≫ j = g w

theorem Plot.post (ha : Plot a z) (r : X ⟶ Y) :
    Plot (fun w => a w ≫ r) z := by
  obtain ⟨T,hT,j,b,hb,he⟩ := ha
  refine ⟨T,hT,j ≫ r,b,hb,?_⟩
  filter_upwards [he] with w hw
  rw [← Category.assoc,hw]

theorem through (t : Point Z) :
    ∃ (T : Scheme.{0}) (_ : IsAffine T) (j : T ⟶ Z) (_ : IsOpenImmersion j)
      (u : Point T), u ≫ j = t := by
  obtain ⟨U,hu,ht,_⟩ := exists_isAffineOpen_mem_and_subset
    (x := t (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  obtain ⟨u,he⟩ := lift_affine_open (s := t) hu ht
  exact ⟨_,inferInstance,hu.fromSpec,inferInstance,u,he⟩

theorem Plot.lift (ha : Plot a z) (r : W ⟶ X) [IsOpenImmersion r]
    {v : Point W} (hv : v ≫ r = a z) :
    ∃ b : ℂ → Point W, AnalyticPoints b z ∧ ∀ᶠ w in 𝓝 z, b w ≫ r = a w := by
  obtain ⟨T,hT,j,b,hb,he⟩ := ha
  let p := pullback.lift (b z) v (he.self_of_nhds.trans hv.symm)
  obtain ⟨Q,hQ,i,hi,u,hu⟩ := through p
  have h₀ : u ≫ i ≫ pullback.fst j r = b z := by
    rw [← Category.assoc,hu]; simp [p]
  obtain ⟨c,hc⟩ := affine_lift (i ≫ pullback.fst j r) hb h₀
  refine ⟨_,hc.analytic.comp (i ≫ pullback.snd j r),?_⟩
  filter_upwards [hc.projects,he] with w hw hw'
  rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc i,
    ← Category.assoc,hw,hw']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
