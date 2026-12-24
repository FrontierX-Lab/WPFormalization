import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellReject
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallRise

/-! Put the reserved side branch after the first hitting child, or
before the last hitting child. In particular the chosen side branch
keeps its original order of children in both orientations. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def segment (right : Bool) (l : Forest) (i : Fin 3) (v r : Forest) : Forest :=
  graft (side right l r) i v (side right r l)

variable {x y : ℤ} {l l' r r' v v' : Forest} {i i' : Fin 3}

theorem segment_weight (right : Bool) (l : Forest) (i : Fin 3) (v r : Forest) :
    treeWeight (segment right l i v r) = treeWeight l * treeWeight v * treeWeight r / 12 := by
  cases right <;> simp [segment, side, graft_weight]
  ring

theorem segment_unique (right : Bool)
    (hl : 0 < floorLabel l x) (hl' : 0 < floorLabel l' x)
    (ht : floorLabel v (offspring x i) ≤ 0) (ht' : floorLabel v' (offspring x i') ≤ 0)
    (he : segment right l i v r = segment right l' i' v' r') :
    l = l' ∧ i = i' ∧ v = v' ∧ r = r' := by
  cases right
  · exact graft_unique hl hl' ht ht' he
  obtain ⟨hr, hi, hv, hl₀⟩ := unique_side (right := true) (l := r) (r := l) (l' := r')
    (r' := l') hl hl' ht ht' he
  exact ⟨hl₀, hi, hv, hr⟩

theorem segment_hit (right : Bool) (l r : Forest) (ht : hit (offspring x i) v) :
    hit x (segment right l i v r) := graft_low _ _ ht

theorem segment_extension (right : Bool) (hx : y < x) {P : Forest → Prop}
    (hl : 0 < floorLabel l x) (r : Forest) (ht : extension right y (offspring x i) P v) :
    extension right y x P (segment right l i v r) := by
  obtain ⟨p, t, hp, hu, rfl⟩ := ht
  refine ⟨(i, side right l r, side right r l) :: p, t, ?_, hu, rfl⟩
  rw [valid]
  exact ⟨hx, by cases right <;> exact hl, hp⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
