import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableEscape
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizablePlane

/-! Bounded affine neighborhoods in a degenerating family. -/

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

def box : Set (Point X) :=
  {x | ∃ w : Point W, w ≫ r = x ∧ bounded (r ≫ p) B w}

theorem box_near {u : I → Point X} {l : Filter I} {x : Point X}
    (h : Converges u l x) (hx : x ∈ box p r B) :
    ∀ᶠ j in l, u j ∈ box p r B := by
  obtain ⟨w,hw,hb⟩ := hx
  obtain ⟨v,hv,he⟩ := h.lift r hw
  exact ((bounds_open _ hv hb).and he).mono fun j hj => ⟨v j,hj.2,hj.1⟩

theorem box_limit (l : Ultrafilter I) (u : I → Point X)
    (h : ∀ᶠ j in (l : Filter I), u j ∈ box p r B ∧ u j ≫ p = 𝟙 _) :
    ∃ x ∈ box p r (B + 1), Converges u l x := by
  classical
  let _ : Nonempty (Point W) := ⟨h.exists.choose_spec.1.choose⟩
  let v j := Classical.epsilon fun w : Point W => w ≫ r = u j ∧ bounded (r ≫ p) B w
  have hv : ∀ᶠ j in (l : Filter I), v j ≫ r = u j ∧ bounded (r ≫ p) B (v j) :=
    h.mono fun _ hj => Classical.epsilon_spec hj.1
  have hs (s : Γ(W, ⊤)) :
      ∃ c : ℂ, Tendsto (fun j => complexPointEval (v j) s) (l : Filter I) (𝓝 c) := by
    obtain ⟨C,hC⟩ := bound_section (r ≫ p) s B
    have hm : ∀ᶠ j in (l : Filter I), complexPointEval (v j) s ∈ closedBall (0 : ℂ) C := by
      filter_upwards [h,hv] with j hj hj'
      rw [mem_closedBall,dist_zero_right]
      exact hC _ (by rw [← Category.assoc,hj'.1,hj.2]) hj'.2
    obtain ⟨c,_,hc⟩ := compact_limit l (isCompact_closedBall (0 : ℂ) C) hm
    exact ⟨c,hc⟩
  choose a ha using hs
  obtain ⟨w,hw⟩ := read_limit a ha
  have hw' : PointLimit v l w := fun s => by rw [hw]; exact ha s
  refine ⟨w ≫ r,⟨w,rfl,?_⟩,W,inferInstance,r,v,w,hw',rfl,hv.mono fun _ hj => hj.1⟩
  intro s hs'
  exact lt_of_le_of_lt (le_of_tendsto (hw' s).norm
    (hv.mono fun _ hj => (hj.2 s hs').le)) (lt_add_one B)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
