import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldGuard
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallGraft

/-! A high common root separates the ascendant chain from the following
side branch, and also protects all previously nested intervals. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {a b A : ℕ} {cap x : ℤ}
variable {l t r : Forest} {i : Fin 3}

private theorem separate_join {u v w : List Site}
    (h : Separate cap u (v ++ w)) (h' : Separate cap v w) : Separate cap (u ++ v) w := by
  intro y hy hw
  rcases List.mem_append.mp hy with hu | hv
  · exact h y hu (List.mem_append_right _ hw)
  · exact h' y hv hw

theorem Tracks.graft (h : Tracks c A (sites (Width.graft l i t r) x)) :
    Tracks c (A + 2 * l.numNodes + 1) (sites t (offspring x i)) := by
  obtain ⟨f, g, hf, hg, he, _, _⟩ := graft_sites l i t r (show x - 1 < x by omega)
  rw [he] at h
  have hi := h.left.right.unmap hf
  rwa [sites_size, ← Nat.add_assoc] at hi

theorem Region.graft (h : Region c a b cap A (Width.graft l i t r) x) (hx : cap < x) :
    Region c a b cap (A + 2 * l.numNodes + 1) t (offspring x i) ∧
    Region c a b cap (A + 2 * l.numNodes + 1 + 2 * t.numNodes + 1) r x := by
  obtain ⟨ha, hb, ht, hl, hr⟩ := h
  obtain ⟨f, g, hf, hg, he, hs, hv⟩ := graft_sites l i t r hx
  have hchild := ht.graft
  rw [he] at ht
  have hrgt := ht.right.unmap hg
  simp only [List.length_append, List.length_map, sites_size] at hrgt
  let B := A + 2 * (Width.graft l i t r).numNodes
  have hl₁ : B + 1 = A + (sites l x ++ (sites t (offspring x i)).map f ++
      (sites r x).map g).length := by
    simp only [B, graft_size, List.length_append, List.length_map, sites_size]
    omega
  have h₁ := ht.anchor (separate_join hs hv) hl₁
  rw [List.append_assoc] at ht hl₁
  have h₂ := ht.anchor hs hl₁
  simp only [List.length_append, List.length_map, sites_size] at h₁ h₂
  let L := A + 2 * l.numNodes + 1
  let M := L + 2 * t.numNodes + 1
  have eL : L = A + (2 * l.numNodes + 1) := by unfold L; omega
  have eM : M = A + (2 * l.numNodes + 1 + (2 * t.numNodes + 1)) := by unfold M L; omega
  have eB : M + 2 * r.numNodes = B := by unfold M L B; rw [graft_size]; omega
  rw [← eL] at h₂
  rw [← eM] at h₁ hrgt
  have hl' : Anchor c a b cap L := hl.inner hr (by unfold L; omega)
    (by change L ≤ B + 1; omega) h₂
  have hm' : Anchor c a b cap M := hl.inner hr (by unfold M L; omega)
    (by change M ≤ B + 1; omega) h₁
  change B ≤ b at hb
  have hla : a ≤ L := by unfold L; omega
  have hma : a ≤ M := by unfold M; omega
  exact ⟨⟨hla, by change L + 2 * t.numNodes ≤ b; omega, hchild, hl', hm'⟩,
    ⟨hma, eB.trans_le hb, hrgt, hm', by rw [eB]; exact hr⟩⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
