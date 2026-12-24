import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableBox

/-! A connected family joining the interior to the exterior meets the bounded annular region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology Set

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Brody
variable {I : Type} {X Y W : Scheme.{0}} [IsAffine W]
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p]
    (r : W ⟶ X) [IsOpenImmersion r] (B : ℝ)

variable [IsAffine Y] (f : X ⟶ Y) [IsSeparated f]

include f

theorem leaves_box {l : Ultrafilter I} {u : I → Point X} {x : Point X}
    (h : Converges u l x) (ha : ∀ᶠ j in (l : Filter I), u j ≫ p = 𝟙 _)
    (hx : ∀ w : Point W, w ≫ r ≠ x) :
    ∀ᶠ j in (l : Filter I), u j ∉ box p r B := by
  by_contra! hn
  obtain ⟨t,⟨w,hw,_⟩,ht⟩ := box_limit p r B l u (hn.and ha)
  exact hx w (hw.trans (ht.unique f h))

theorem cross_box {M : Type} [TopologicalSpace M] {s : Set M}
    (hs : _root_.IsPreconnected s) (u : M → Point X)
    (hu : ∀ x, Converges u (𝓝 x) (u x)) (ha : ∀ x, u x ≫ p = 𝟙 _)
    {a b : M} (ha' : a ∈ s) (hb' : b ∈ s) (hia : u a ∈ box p r B)
    (hob : u b ∉ box p r B) :
    ∃ x ∈ s, u x ∈ box p r (B+1) ∧ u x ∉ box p r B := by
  let U := u ⁻¹' box p r B
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => box_near p r B (hu x) hx
  have he (x : M) (hx : x ∈ closure U) : u x ∈ box p r (B+1) := by
    obtain ⟨l,hl,hl'⟩ := mem_closure_iff_ultrafilter.mp hx
    have hj : ∀ᶠ j in (l : Filter M), u j ∈ box p r B := hl
    obtain ⟨y,hy,hy'⟩ := box_limit p r B l u (hj.and (Eventually.of_forall ha))
    have h : Converges u l (u x) :=
      (hu x).along (t := id) (tendsto_id.mono_left hl')
    exact (hy'.unique f h) ▸ hy
  by_contra! hn
  have hs' : s ⊆ U ∪ (closure U)ᶜ := fun x hx =>
    or_iff_not_imp_right.mpr fun hz => hn x hx (he x (not_not.mp hz))
  have hd : Disjoint U (closure U)ᶜ :=
    disjoint_left.mpr fun _ hx hx' => hx' (subset_closure hx)
  rcases hs.subset_or_subset ho isClosed_closure.isOpen_compl hd hs' with h|h
  · exact hob (h hb')
  · exact h ha' (subset_closure (show a ∈ U from hia))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
